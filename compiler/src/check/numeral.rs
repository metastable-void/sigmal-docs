// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
mod float;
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
        if matches!(ty, FLOAT32 | FLOAT64) {
            let value = Numeral::parse(text).float(self.kernel, ty)?;
            return Ok(Item {
                value: self.kernel.put(value)?,
                ty,
            });
        }
        let rational = match (self.int, self.rat) {
            _ if matches!(ty, NAT | U8 | U16 | U32 | U64) => None,
            (Some(int), _) if self.kernel.equal(int, ty, 0)? => None,
            (_, Some((rat, proof))) if self.kernel.equal(rat, ty, 0)? => Some((rat, proof)),
            _ => return Err(Diagnostic::new(0..0, "expected type cannot take a numeral")),
        };
        let number = Numeral::parse(text);
        if rational.is_none() && number.shift < 0 {
            return Err(Diagnostic::new(0..0, "fractional value at an integer type"));
        }
        if matches!(ty, U8 | U16 | U32 | U64) {
            let value = number.word(ty)?;
            return Ok(Item {
                value: self.kernel.put(value)?,
                ty,
            });
        }
        let (n, d) = number.fraction(self.kernel)?;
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

// The lexer has already validated the digits, separators and exponent.
pub(super) fn decimal(text: &str) -> bool {
    !text.starts_with("0x") && text.contains(['.', 'e', 'E'])
}

struct Numeral {
    digits: String,
    radix: u32,
    shift: i64,
}

impl Numeral {
    fn parse(text: &str) -> Self {
        let text = text.replace('_', "");
        let radix = match text.get(..2) {
            Some("0x") => 16,
            Some("0o") => 8,
            Some("0b") => 2,
            _ => 10,
        };
        if !decimal(&text) {
            let start = if radix == 10 { 0 } else { 2 };
            return Self {
                digits: text[start..].into(),
                radix,
                shift: 0,
            };
        }

        let (mantissa, exp) = text.split_once(['e', 'E']).unwrap_or((&text, "0"));
        let scale = mantissa.split_once('.').map_or(0, |(_, s)| s.len() as i64);
        let coefficient = mantissa.replace('.', "");
        let significant = coefficient.trim_start_matches('0');
        let trimmed = significant.trim_end_matches('0');
        if trimmed.is_empty() {
            return Self {
                digits: "0".into(),
                radix,
                shift: 0,
            };
        }
        let exponent = exp.parse::<i64>().unwrap_or(if exp.starts_with('-') {
            i64::MIN
        } else {
            i64::MAX
        });
        let shift = exponent
            .saturating_sub(scale)
            .saturating_add((significant.len() - trimmed.len()) as i64);
        Self {
            digits: trimmed.into(),
            radix,
            shift,
        }
    }

    // A fixed-width target can reject an out-of-range exponent immediately.
    fn word(&self, ty: Id) -> Result<Node> {
        let overflow = || {
            Diagnostic::new(
                0..0,
                match ty {
                    U8 => "literal exceeds U8",
                    U16 => "literal exceeds U16",
                    U32 => "literal exceeds U32",
                    U64 => "literal exceeds U64",
                    _ => unreachable!(),
                },
            )
        };
        let n = u64::from_str_radix(&self.digits, self.radix).map_err(|_| overflow())?;
        let power = u32::try_from(self.shift).map_err(|_| overflow())?;
        let value = 10u64
            .checked_pow(power)
            .and_then(|factor| n.checked_mul(factor))
            .ok_or_else(overflow)?;
        Ok(match ty {
            U8 => Node::Byte(value.try_into().map_err(|_| overflow())?),
            U16 => Node::Word16(value.try_into().map_err(|_| overflow())?),
            U32 => Node::Word(value.try_into().map_err(|_| overflow())?),
            U64 => Node::Word64(value),
            _ => unreachable!(),
        })
    }

    fn fraction(self, k: &mut Kernel) -> Result<(Nat, Nat)> {
        if self.shift >= 0 {
            let n = Nat::digits(k, &self.digits, self.radix, self.shift as u64)?;
            return Ok((n, Nat::Small(1)));
        }
        // With trailing zeros removed, at most one prime divides the
        // numerator. Cancel before constructing either large magnitude.
        let scale = self.shift.unsigned_abs();
        let mut digits = self.digits.into_bytes();
        let (mut twos, mut fives) = (scale, scale);
        for (divisor, power) in [(2, &mut twos), (5, &mut fives)] {
            while *power > 0 && (digits[digits.len() - 1] - b'0').is_multiple_of(divisor) {
                k.spend(digits.len())?;
                let mut carry = 0;
                for digit in &mut digits {
                    let n = 10 * carry + (*digit - b'0');
                    *digit = b'0' + n / divisor;
                    carry = n % divisor;
                }
                *power -= 1;
            }
        }
        let d = Nat::denominator(k, twos, fives)?;
        let n = Nat::digits(k, core::str::from_utf8(&digits).unwrap(), 10, 0)?;
        Ok((n, d))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fraction(text: &str) -> Result<(u128, u128)> {
        let mut kernel = Kernel::new(crate::Limits::default())?;
        let (n, d) = Numeral::parse(text).fraction(&mut kernel)?;
        Ok((n.as_u128().unwrap(), d.as_u128().unwrap()))
    }

    #[test]
    fn decimal_grid_preserves_magnitude_and_removes_common_factors() {
        for scale in 0..=4 {
            let denominator = 10u128.pow(scale);
            for coefficient in 0..=1000 {
                let text = format!("{coefficient}e-{scale}");
                let (p, q) = fraction(&text).unwrap();
                assert_eq!(p * denominator, q * coefficient, "{text}");
                assert!(q > 0);
                for factor in [2, 5] {
                    assert!(p % factor != 0 || q % factor != 0, "{text}");
                }
            }
        }
    }

    #[test]
    fn reduce_before_building_the_denominator() {
        assert_eq!(fraction("0.000e999999999999999999999999").unwrap(), (0, 1));
        assert_eq!(fraction("5e-39").unwrap(), (1, 2 * 10u128.pow(38)));
        assert_eq!(
            fraction("3402823669209384634633746074317682114550e-1").unwrap(),
            (u128::MAX, 1)
        );
        assert_eq!(
            fraction("1701411834604692317316873037158841057275e-1").unwrap(),
            (u128::MAX, 2)
        );
        for src in [
            "1e-4294967296",
            "1e-99999999999999999999999",
            "1e+99999999999999999999999",
        ] {
            assert_eq!(fraction(src).unwrap_err().kind, crate::ErrorKind::Limit);
        }
    }
}
