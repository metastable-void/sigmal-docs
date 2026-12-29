// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Compact closed naturals. The kernel still exposes Zero or one successor
//! at a time. Large magnitudes share their bytes across terms and keys.
use super::Kernel;
use crate::Result;
#[cfg(not(target_has_atomic = "ptr"))]
pub(crate) use alloc::rc::Rc as Shared;
#[cfg(target_has_atomic = "ptr")]
pub(crate) use alloc::sync::Arc as Shared;
use alloc::vec::Vec;
use core::{cmp::Ordering, fmt};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Nat {
    Small(u128),
    Large(Wide),
}

// Only from_bytes can construct a wide value. Its last byte is nonzero
// and it has more than 16 bytes, so the two representations never overlap.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Wide(Shared<[u8]>);

impl Ord for Nat {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Small(x), Self::Small(y)) => x.cmp(y),
            (Self::Small(_), _) => Ordering::Less,
            (_, Self::Small(_)) => Ordering::Greater,
            (Self::Large(x), Self::Large(y)) => compare(&x.0, &y.0),
        }
    }
}

impl PartialOrd for Nat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Nat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Small(n) => n.fmt(f),
            Self::Large(w) => {
                let bytes = &w.0;
                if bytes.len() > 32 {
                    return write!(
                        f,
                        "0x{:02x}{:02x}…{:02x}{:02x} ({} bytes)",
                        bytes[bytes.len() - 1],
                        bytes[bytes.len() - 2],
                        bytes[1],
                        bytes[0],
                        bytes.len()
                    );
                }
                f.write_str("0x")?;
                for byte in bytes.iter().rev() {
                    write!(f, "{byte:02x}")?;
                }
                Ok(())
            }
        }
    }
}

impl Wide {
    pub fn bytes(&self) -> &[u8] {
        &self.0
    }
}

impl Nat {
    pub fn as_u128(&self) -> Option<u128> {
        match self {
            Self::Small(n) => Some(*n),
            Self::Large(_) => None,
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        match self {
            Self::Small(n) => {
                let len = (u128::BITS - n.leading_zeros()).div_ceil(8) as usize;
                n.to_le_bytes()[..len].to_vec()
            }
            Self::Large(w) => w.0.to_vec(),
        }
    }

    pub(crate) fn from_bytes(bytes: Vec<u8>) -> Self {
        debug_assert_ne!(bytes.last(), Some(&0));
        if bytes.len() <= 16 {
            let mut small = [0; 16];
            small[..bytes.len()].copy_from_slice(&bytes);
            Self::Small(u128::from_le_bytes(small))
        } else {
            Self::Large(Wide(bytes.into()))
        }
    }

    fn copy(&self, k: &mut Kernel) -> Result<Vec<u8>> {
        if let Self::Large(w) = self {
            k.spend(w.0.len())?;
        }
        Ok(self.to_bytes())
    }

    pub fn successor(&self, k: &mut Kernel) -> Result<Self> {
        if let Self::Small(n) = self
            && let Some(next) = n.checked_add(1)
        {
            return Ok(Self::Small(next));
        }
        let mut bytes = self.copy(k)?;
        mul_add(&mut bytes, 1, &[1]);
        Ok(Self::from_bytes(bytes))
    }

    pub fn distance(&self, k: &mut Kernel, n: &Self) -> Result<Self> {
        if let Self::Small(limit) = self {
            return Ok(Self::Small(
                limit.saturating_sub(n.as_u128().unwrap_or(u128::MAX)),
            ));
        }
        let mut left = self.copy(k)?;
        let right = n.copy(k)?;
        if compare(&left, &right) != Ordering::Greater {
            return Ok(Self::Small(0));
        }
        subtract(&mut left, &right);
        Ok(Self::from_bytes(left))
    }

    // The caller has established that the prefix fits.
    pub fn remove(&self, k: &mut Kernel, count: usize) -> Result<Self> {
        if let Self::Small(n) = self {
            return Ok(Self::Small(n - count as u128));
        }
        let mut bytes = self.copy(k)?;
        subtract(&mut bytes, &count.to_le_bytes());
        Ok(Self::from_bytes(bytes))
    }

    // Parse validated nonempty ASCII digits in blocks that fit in u32.
    pub fn digits(k: &mut Kernel, digits: &str, radix: u32, power: u64) -> Result<Self> {
        if let Ok(n) = u128::from_str_radix(digits, radix)
            && let Ok(exp) = u32::try_from(power)
            && let Some(p) = 10u128.checked_pow(exp)
            && let Some(n) = n.checked_mul(p)
        {
            return Ok(Self::Small(n));
        }
        let block = match radix {
            2 => 31,
            8 => 10,
            10 => 9,
            16 => 7,
            _ => unreachable!(),
        };
        let mut bytes = Vec::new();
        for chunk in digits.as_bytes().chunks(block) {
            k.spend(bytes.len().max(1))?;
            let part = u32::from_str_radix(core::str::from_utf8(chunk).unwrap(), radix).unwrap();
            mul_add(
                &mut bytes,
                radix.pow(chunk.len() as u32),
                &part.to_le_bytes(),
            );
        }
        scale(k, &mut bytes, 10, power)?;
        Ok(Self::from_bytes(bytes))
    }

    pub(crate) fn advance(&self, k: &mut Kernel, stride: u32, start: &Self) -> Result<Self> {
        if let (Self::Small(n), Self::Small(base)) = (self, start)
            && let Some(value) = n
                .checked_mul(stride.into())
                .and_then(|x| x.checked_add(*base))
        {
            return Ok(Self::Small(value));
        }
        let mut bytes = self.copy(k)?;
        mul_add(&mut bytes, stride, &start.copy(k)?);
        Ok(Self::from_bytes(bytes))
    }

    // Return (2^width, x mod 2^width). A negative tag denotes -1 - self.
    pub(super) fn residue(
        &self,
        k: &mut Kernel,
        width: &Nat,
        negative: bool,
    ) -> Result<(Self, Self)> {
        let bits = width
            .as_u128()
            .and_then(|w| usize::try_from(w).ok())
            .ok_or_else(|| crate::Diagnostic::limit("checking step limit exceeded"))?;
        let len = bits.div_ceil(8);
        k.spend(len)?;
        let bound = Self::denominator(k, bits as u64, 0)?;
        let mut bytes = self.copy(k)?;
        bytes.truncate(len);
        if negative {
            bytes.resize(len, 0);
            for b in &mut bytes {
                *b = !*b;
            }
        }
        if !bits.is_multiple_of(8) && bytes.len() == len {
            bytes[len - 1] &= (1 << (bits % 8)) - 1;
        }
        trim(&mut bytes);
        Ok((bound, Self::from_bytes(bytes)))
    }

    pub fn denominator(k: &mut Kernel, twos: u64, fives: u64) -> Result<Self> {
        let mut bytes = alloc::vec![1];
        scale(k, &mut bytes, 2, twos)?;
        scale(k, &mut bytes, 5, fives)?;
        Ok(Self::from_bytes(bytes))
    }

    // Only the checked gcd definition on two closed naturals uses this shortcut.
    pub fn gcd(&self, k: &mut Kernel, other: &Self, depth: usize) -> Result<Self> {
        if let (Some(mut x), Some(mut y)) = (self.as_u128(), other.as_u128()) {
            while y != 0 {
                k.step(depth)?;
                (x, y) = (y, x % y);
            }
            return Ok(Self::Small(x));
        }
        let mut x = self.copy(k)?;
        let mut y = other.copy(k)?;
        if x.is_empty() || y.is_empty() {
            return Ok(if x.is_empty() {
                other.clone()
            } else {
                self.clone()
            });
        }
        // Binary gcd removes powers of two and subtracts the smaller odd
        // operand from the larger. Each pass decreases their sum.
        let mut common = 0;
        loop {
            k.spend(x.len() + y.len())?;
            if x == [1] || y == [1] {
                x = alloc::vec![1];
                break;
            }
            let even_x = x[0] & 1 == 0;
            let even_y = y[0] & 1 == 0;
            if even_x || even_y {
                if even_x && even_y {
                    common += 1;
                }
                if even_x {
                    halve(&mut x);
                }
                if even_y {
                    halve(&mut y);
                }
                continue;
            }
            match compare(&x, &y) {
                Ordering::Equal => break,
                Ordering::Greater => subtract(&mut x, &y),
                Ordering::Less => subtract(&mut y, &x),
            }
        }
        scale(k, &mut x, 2, common)?;
        Ok(Self::from_bytes(x))
    }
}

fn compare(x: &[u8], y: &[u8]) -> Ordering {
    x.len()
        .cmp(&y.len())
        .then_with(|| x.iter().rev().cmp(y.iter().rev()))
}

fn trim(bytes: &mut Vec<u8>) {
    while bytes.last() == Some(&0) {
        bytes.pop();
    }
}

fn subtract(x: &mut Vec<u8>, y: &[u8]) {
    let mut borrow = 0;
    for (i, byte) in x.iter_mut().enumerate() {
        let n = i16::from(*byte) - i16::from(y.get(i).copied().unwrap_or(0)) - borrow;
        *byte = n as u8;
        borrow = i16::from(n < 0);
    }
    debug_assert_eq!(borrow, 0);
    trim(x);
}

fn halve(x: &mut Vec<u8>) {
    let mut carry = 0;
    for byte in x.iter_mut().rev() {
        let high = *byte << 7;
        *byte = (*byte >> 1) | carry;
        carry = high;
    }
    trim(x);
}

// x = factor * x + add, least significant byte first. The carry never
// exceeds factor, even with a full byte of the addend at every position.
fn mul_add(x: &mut Vec<u8>, factor: u32, add: &[u8]) {
    x.resize(x.len().max(add.len()), 0);
    let mut carry = 0;
    for (i, byte) in x.iter_mut().enumerate() {
        let extra = add.get(i).copied().unwrap_or(0);
        let n = u64::from(*byte) * u64::from(factor) + u64::from(extra) + carry;
        *byte = n as u8;
        carry = n >> 8;
    }
    while carry != 0 {
        x.push(carry as u8);
        carry >>= 8;
    }
    trim(x);
}

fn scale(k: &mut Kernel, bytes: &mut Vec<u8>, factor: u32, mut power: u64) -> Result<()> {
    let block = match factor {
        2 => 31,
        5 => 13,
        10 => 9,
        _ => unreachable!(),
    };
    // The result of scaling a positive number needs at least power / 8
    // bytes. Check before narrowing the exponent or allocating any of them.
    if power / 8 > k.remaining as u64 {
        return Err(crate::Diagnostic::limit("checking step limit exceeded"));
    }
    while power != 0 {
        k.spend(bytes.len().max(1))?;
        let step = power.min(block);
        mul_add(bytes, factor.pow(step as u32), &[]);
        power -= step;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Limits;
    use alloc::vec;

    fn power(bit: usize) -> Nat {
        let mut bytes = vec![0; bit / 8 + 1];
        bytes[bit / 8] = 1 << (bit % 8);
        Nat::from_bytes(bytes)
    }

    #[test]
    fn carries_borrows_order_and_width_changes() {
        let mut k = Kernel::new(Limits::default()).unwrap();
        for n in [128, 136, 256, 1024] {
            let ones = Nat::from_bytes(vec![255; n / 8]);
            let next = ones.successor(&mut k).unwrap();
            assert_eq!(next, power(n));
            assert!(next > ones);
            assert_eq!(next.remove(&mut k, 1).unwrap(), ones);
            assert_eq!(next.distance(&mut k, &ones).unwrap(), Nat::Small(1));
            assert_eq!(ones.distance(&mut k, &next).unwrap(), Nat::Small(0));
            assert_eq!(next.distance(&mut k, &next).unwrap(), Nat::Small(0));
            assert_eq!(next.distance(&mut k, &Nat::Small(1)).unwrap(), ones);
        }
        let n = power(128)
            .successor(&mut k)
            .unwrap()
            .successor(&mut k)
            .unwrap();
        assert_eq!(n.remove(&mut k, 3).unwrap(), Nat::Small(u128::MAX));
        // Low byte order is opposite to numeric order.
        let a = power(128).successor(&mut k).unwrap();
        assert!(a < power(129));
    }

    #[test]
    fn a_fixed_stride_carries_across_the_inline_boundary() {
        let mut k = Kernel::new(Limits::default()).unwrap();
        for width in [128, 136, 1024] {
            let ones = Nat::from_bytes(vec![255; width / 8]);
            // (2^32 - 1) * x + x = x shifted left by four bytes.
            let mut expected = vec![0; 4];
            expected.extend(ones.to_bytes());
            assert_eq!(
                ones.advance(&mut k, u32::MAX, &ones).unwrap().to_bytes(),
                expected
            );
            for (count, base) in [(&ones, &Nat::Small(1)), (&Nat::Small(1), &ones)] {
                assert_eq!(count.advance(&mut k, 1, base).unwrap(), power(width));
            }
        }
        let wide = power(1024);
        for (count, base) in [(&wide, &Nat::Small(1)), (&Nat::Small(1), &wide)] {
            k.remaining = 128;
            let err = count.advance(&mut k, 1, base).unwrap_err();
            assert_eq!(err.kind, crate::ErrorKind::Limit);
        }
    }

    #[test]
    fn wide_gcd_preserves_the_common_power_of_two() {
        let mut k = Kernel::new(Limits::default()).unwrap();
        let mut triple = power(128).to_bytes();
        mul_add(&mut triple, 3, &[]);
        for (x, y, answer) in [
            (power(128), Nat::Small(0), power(128)),
            (power(200), power(130), power(130)),
            (Nat::from_bytes(triple), power(64), power(64)),
            (
                power(128).successor(&mut k).unwrap(),
                power(128),
                Nat::Small(1),
            ),
        ] {
            assert_eq!(x.gcd(&mut k, &y, 0).unwrap(), answer);
            assert_eq!(y.gcd(&mut k, &x, 0).unwrap(), answer);
        }
        // Scaling both operands leaves the small Euclidean algorithm
        // available as an independent oracle for binary gcd.
        for a in 1u128..=12 {
            for b in 1u128..=12 {
                let mut x = a;
                let mut y = b;
                while y != 0 {
                    (x, y) = (y, x % y);
                }
                let scaled = |n: u128| {
                    let mut digits = vec![0; 16];
                    digits.push(n as u8);
                    Nat::from_bytes(digits)
                };
                assert_eq!(scaled(a).gcd(&mut k, &scaled(b), 0).unwrap(), scaled(x));
            }
        }
    }
}
