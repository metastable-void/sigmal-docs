// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Round a nonnegative source numeral once, using only integer arithmetic.
use super::*;
use core::cmp::Ordering;

struct Format {
    fraction_bits: u32,
    bias: i32,
    min_order: i64,
    max_order: i64,
    midpoint_digits: usize,
    overflow: &'static str,
}

const BINARY32: Format = Format {
    fraction_bits: 23,
    bias: 127,
    min_order: -46,
    max_order: 38,
    midpoint_digits: 113,
    overflow: "literal overflows Float32",
};

const BINARY64: Format = Format {
    fraction_bits: 52,
    bias: 1023,
    min_order: -324,
    max_order: 308,
    midpoint_digits: 768,
    overflow: "literal overflows Float64",
};

impl Numeral {
    pub(super) fn float(&self, k: &mut Kernel, ty: Id) -> Result<Node> {
        match ty {
            FLOAT32 => Ok(Node::Float32(BINARY32.round(k, self)? as u32)),
            FLOAT64 => Ok(Node::Float64(BINARY64.round(k, self)?)),
            _ => unreachable!(),
        }
    }
}

impl Format {
    fn round(&self, k: &mut Kernel, number: &Numeral) -> Result<u64> {
        let overflow = || Diagnostic::new(0..0, self.overflow);
        let digits = number.digits.trim_start_matches('0');
        if digits.is_empty() {
            return Ok(0);
        }
        let (prefix, shift, sticky) = if number.radix == 10 {
            let order = number.shift.saturating_add((digits.len() - 1) as i64);
            if order < self.min_order {
                return Ok(0);
            }
            if order > self.max_order {
                return Err(overflow());
            }
            // Every midpoint has a terminating decimal expansion within
            // this prefix. A discarded nonzero digit can only break a tie.
            let keep = digits.len().min(self.midpoint_digits);
            let (prefix, rest) = digits.split_at(keep);
            (
                prefix,
                order + 1 - keep as i64,
                rest.bytes().any(|d| d != b'0'),
            )
        } else {
            let bits = number.radix.ilog2() as usize;
            if digits.len() > (self.bias as usize + 1).div_ceil(bits) {
                return Err(overflow());
            }
            (digits, 0, false)
        };
        let n = Nat::digits(k, prefix, number.radix, shift.max(0) as u64)?.to_bytes();
        let places = (-shift).max(0) as u64;
        let d = Nat::denominator(k, places, places)?.to_bytes();

        // Positive codes increase in numerical order. Include one final
        // candidate at 2^(bias + 1) so ties at overflow follow the same rule.
        let limit = (2 * self.bias as u64 + 1) << self.fraction_bits;
        let (mut low, mut high) = (0, limit);
        let (mut left, mut right) = (Vec::new(), Vec::new());
        while low < high {
            let lower = low + (high - low) / 2;
            let field = (lower >> self.fraction_bits) as i32;
            let hidden = 1u64 << self.fraction_bits;
            let mut m = lower & (hidden - 1);
            if field != 0 {
                m += hidden;
            }
            // Compare n/d with (2m + 1) * 2^e. Zero and all subnormals
            // have the same spacing as the smallest normal numbers.
            let e = field.max(1) - self.bias - self.fraction_bits as i32 - 1;
            k.spend(n.len() + d.len() + e.unsigned_abs() as usize / 8 + 8)?;
            scaled(&mut left, &n, 1, (-e).max(0) as usize);
            scaled(&mut right, &d, 2 * m + 1, e.max(0) as usize);
            let order = left
                .len()
                .cmp(&right.len())
                .then_with(|| left.iter().rev().cmp(right.iter().rev()));
            if order == Ordering::Greater
                || (order == Ordering::Equal && (sticky || lower & 1 == 1))
            {
                low = lower + 1;
            } else {
                high = lower;
            }
        }
        (low != limit).then_some(low).ok_or_else(overflow)
    }
}

// Write bytes * factor * 2^shift in minimal little-endian form.
// The input is positive and the factor has at most 54 bits.
fn scaled(out: &mut Vec<u8>, bytes: &[u8], factor: u64, shift: usize) {
    out.clear();
    out.resize(shift / 8, 0);
    let multiplier = u128::from(factor) << (shift % 8);
    let mut carry = 0;
    for &byte in bytes {
        let product = u128::from(byte) * multiplier + carry;
        out.push(product as u8);
        carry = product >> 8;
    }
    while carry != 0 {
        out.push(carry as u8);
        carry >>= 8;
    }
}
