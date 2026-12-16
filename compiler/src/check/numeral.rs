// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

const EUCLID: &[u8] = include_bytes!("../../../book/src/examples/bounded-euclid.sigmal");
const RATIONAL: &[u8] = include_bytes!("../../../book/src/examples/rational-profile.sigmal");

impl Checker<'_> {
    // The bootstrap checker shares only the arena and its resource budget.
    // It has a private resolver and no access to the caller's lexical scope.
    pub(super) fn ensure_numbers(&mut self) -> Result<(Id, Id)> {
        if let (Some(int), Some((rat, _))) = (self.int, self.rat) {
            return Ok((int, rat));
        }
        if self.int.is_some() {
            return Err(Diagnostic::new(0..0, "cycle in the numeric profile"));
        }
        let private = Compiler::new();
        let mut loader = Checker::new(&private, self.kernel);
        let (int, rat, proof) = loader.check_numbers().map_err(profile_error)?;
        self.int = Some(int);
        self.rat = Some((rat, proof));
        Ok((int, rat))
    }

    fn check_numbers(&mut self) -> Result<(Id, Id, Item)> {
        let nat = Item {
            value: NAT,
            ty: TYPE,
        };
        let boolean = Item {
            value: BOOL,
            ty: TYPE,
        };
        let mut env = Env::default();
        env.names.insert("Nat".into(), nat);
        let signed = parser::parse("#@{} { Nonnegative(n : Nat); NegativeStep(n : Nat); }")?;
        let int = self.term(&signed, &mut env, Some(TYPE), 0)?;
        self.int = Some(int.value);

        let naturals = self.record(alloc::vec![("Nat".into(), nat)])?;
        self.profile.insert("naturals".into(), naturals);
        let gcd = self.unit(EUCLID, Origin::Profile, 0)?;
        self.kernel.gcd = Some(gcd.value);
        let arithmetic = self.record(alloc::vec![
            ("Nat".into(), nat),
            ("Int".into(), int),
            ("Bool".into(), boolean),
            ("gcd".into(), gcd)
        ])?;
        self.profile.insert("arithmetic".into(), arithmetic);
        let profile = self.unit(RATIONAL, Origin::Profile, 0)?;
        let rat = self.field(profile, &"R".into())?;
        let proof = self.field(profile, &"witness".into())?;
        Ok((int.value, rat.value, proof))
    }

    pub(super) fn number(&mut self, text: &str, expected: Option<Id>) -> Result<Item> {
        let ty = match expected {
            Some(ty) => ty,
            None if decimal(text) => self.ensure_numbers()?.1,
            None => NAT,
        };
        let rational = match (self.int, self.rat) {
            _ if matches!(ty, NAT | U8 | U32) => None,
            (Some(int), _) if self.kernel.equal(int, ty, 0)? => None,
            (_, Some((rat, proof))) if self.kernel.equal(rat, ty, 0)? => Some((rat, proof)),
            _ => return Err(Diagnostic::new(0..0, "expected type cannot take a numeral")),
        };
        let (n, d) = fraction(text, rational.is_none())?;
        if ty == U8 {
            let byte = u8::try_from(n).map_err(|_| Diagnostic::new(0..0, "literal exceeds U8"))?;
            return Ok(Item {
                value: self.kernel.put(Node::Byte(byte))?,
                ty,
            });
        }
        if ty == U32 {
            let word =
                u32::try_from(n).map_err(|_| Diagnostic::new(0..0, "literal exceeds U32"))?;
            return Ok(Item {
                value: self.kernel.put(Node::Word(word))?,
                ty,
            });
        }
        let natural = Item {
            value: self.kernel.natural(n)?,
            ty: NAT,
        };
        if ty == NAT {
            return Ok(natural);
        }
        let int = Item {
            value: self
                .int
                .ok_or_else(|| Diagnostic::new(0..0, "missing signed integer type"))?,
            ty: TYPE,
        };
        let positive = self.field(int, &"Nonnegative".into())?;
        let numerator = self.apply_number(positive, natural)?;
        let Some((rat, proof)) = rational else {
            return Ok(numerator);
        };
        let make = self.field(
            Item {
                value: rat,
                ty: TYPE,
            },
            &"Make".into(),
        )?;
        let denominator = Item {
            value: self.kernel.natural(d)?,
            ty: NAT,
        };
        let f = self.apply_number(make, numerator)?;
        let f = self.apply_number(f, denominator)?;
        self.apply_number(f, proof)
    }

    fn apply_number(&mut self, f: Item, arg: Item) -> Result<Item> {
        let Node::Pi {
            var,
            domain,
            result,
        } = *self.kernel.get(f.ty)
        else {
            return Err(Diagnostic::new(0..0, "invalid numeral constructor"));
        };
        if !self.kernel.equal(domain, arg.ty, 0)? {
            return Err(Diagnostic::new(
                0..0,
                "invalid numeral constructor argument",
            ));
        }
        Ok(Item {
            value: self.kernel.apply(f.value, arg.value, 0)?,
            ty: self.kernel.replace(result, var, arg.value, 0)?,
        })
    }
}

// Embedded sources have their own offsets. Let the caller attach the
// location of the projection or numeral that requested them.
pub(super) fn profile_error(mut error: Diagnostic) -> Diagnostic {
    error.span = 0..0;
    error.unit = None;
    error
}

fn limit() -> Diagnostic {
    Diagnostic::limit("number exceeds this compiler's 128-bit numerator or denominator limit")
}

// The lexer has already validated the digits, separators and exponent.
pub(super) fn decimal(text: &str) -> bool {
    !text.starts_with("0x") && text.contains(['.', 'e', 'E'])
}

fn fraction(text: &str, integer: bool) -> Result<(u128, u128)> {
    let text = text.replace('_', "");
    let (base, digits) = match text.get(..2) {
        Some("0x") => (16, &text[2..]),
        Some("0o") => (8, &text[2..]),
        Some("0b") => (2, &text[2..]),
        _ => (10, text.as_str()),
    };
    if !decimal(&text) {
        return Ok((u128::from_str_radix(digits, base).map_err(|_| limit())?, 1));
    }
    let (mantissa, exp) = digits.split_once(['e', 'E']).unwrap_or((digits, "0"));
    let scale = mantissa.split_once('.').map_or(0, |(_, s)| s.len() as i64);
    let coefficient = mantissa.replace('.', "");
    let significant = coefficient.trim_start_matches('0');
    let trimmed = significant.trim_end_matches('0');
    if trimmed.is_empty() {
        return Ok((0, 1));
    }
    let exponent = exp.parse::<i64>().unwrap_or(if exp.starts_with('-') {
        i64::MIN
    } else {
        i64::MAX
    });
    let shift = exponent
        .saturating_sub(scale)
        .saturating_add((significant.len() - trimmed.len()) as i64);
    if shift >= 0 {
        let factor = 10u128
            .checked_pow(shift.try_into().map_err(|_| limit())?)
            .ok_or_else(limit)?;
        let n = trimmed.parse::<u128>().map_err(|_| limit())?;
        return Ok((n.checked_mul(factor).ok_or_else(limit)?, 1));
    }
    if integer {
        return Err(Diagnostic::new(0..0, "fractional value at an integer type"));
    }

    // No trailing zero remains, so at least one of 2^k and 5^k survives
    // intact in the denominator. A fitting numerator has at most 39 digits
    // after division by a factor of 10^k.
    let k = shift.unsigned_abs();
    if k >= 128 || trimmed.len() > 39 + k as usize {
        return Err(limit());
    }
    let mut digits: Vec<_> = trimmed.bytes().map(|b| b - b'0').collect();
    let mut denominator = 1u128;
    for divisor in [2, 5] {
        let mut power = k as u32;
        while power > 0 && digits[digits.len() - 1] % divisor == 0 {
            let mut carry = 0;
            for digit in &mut digits {
                let n = 10 * carry + *digit;
                *digit = n / divisor;
                carry = n % divisor;
            }
            power -= 1;
        }
        let factor = u128::from(divisor).checked_pow(power).ok_or_else(limit)?;
        denominator = denominator.checked_mul(factor).ok_or_else(limit)?;
    }
    let numerator = digits
        .into_iter()
        .try_fold(0u128, |n, digit| {
            n.checked_mul(10)?.checked_add(u128::from(digit))
        })
        .ok_or_else(limit)?;
    Ok((numerator, denominator))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decimal_grid_preserves_magnitude_and_removes_common_factors() {
        for scale in 0..=4 {
            let denominator = 10u128.pow(scale);
            for coefficient in 0..=1000 {
                let text = format!("{coefficient}e-{scale}");
                let (p, q) = fraction(&text, false).unwrap();
                assert_eq!(p * denominator, q * coefficient, "{text}");
                assert!(q > 0);
                for factor in [2, 5] {
                    assert!(p % factor != 0 || q % factor != 0, "{text}");
                }
            }
        }
    }

    #[test]
    fn reduce_before_applying_limits() {
        assert_eq!(
            fraction("0.000e999999999999999999999999", false).unwrap(),
            (0, 1)
        );
        assert_eq!(fraction("5e-39", false).unwrap(), (1, 2 * 10u128.pow(38)));
        assert_eq!(
            fraction("3402823669209384634633746074317682114550e-1", true).unwrap(),
            (u128::MAX, 1)
        );
        assert_eq!(
            fraction("1701411834604692317316873037158841057275e-1", false).unwrap(),
            (u128::MAX, 2)
        );
        for src in [
            "1e-39",
            "1e-99999999999999999999999",
            "1e+99999999999999999999999",
        ] {
            assert_eq!(
                fraction(src, false).unwrap_err().kind,
                crate::ErrorKind::Limit
            );
        }
    }
}
