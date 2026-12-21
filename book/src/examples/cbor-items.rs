// Deterministic CBOR items shared by the proof, layout and binding fixtures.
#[derive(Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) enum Item {
    Uint(u64),
    Bytes(Vec<u8>),
    Text(String),
    Array(Vec<Item>),
}
#[allow(unused_imports)]
use Item::{Array, Bytes, Text, Uint};

// A rejected package can already contain a complete, deeply nested child.
// Empty each array before Rust drops it, including on error paths.
impl Drop for Item {
    fn drop(&mut self) {
        let Array(children) = self else { return };
        let mut pending = core::mem::take(children);
        while let Some(mut child) = pending.pop() {
            if let Array(items) = &mut child {
                pending.append(items);
            }
        }
    }
}

impl Clone for Item {
    fn clone(&self) -> Item {
        fn shallow(item: &Item) -> Item {
            match item {
                Uint(n) => Uint(*n),
                Text(s) => Text(s.clone()),
                Bytes(b) => Bytes(b.clone()),
                Array(items) => Array(Vec::with_capacity(items.len())),
            }
        }
        let mut copy = shallow(self);
        let (Array(items), Array(children)) = (self, &mut copy) else { return copy };
        let mut pending = vec![(items, children)];
        while let Some((items, children)) = pending.pop() {
            children.extend(items.iter().map(shallow));
            for (from, to) in items.iter().zip(children) {
                if let (Array(src), Array(dst)) = (from, to) {
                    pending.push((src, dst));
                }
            }
        }
        copy
    }
}

type Checked<T> = Result<T, String>;
const DEPTH_LIMIT: usize = 4096;
const DEPTH_EXHAUSTED: &str = "array nesting limit, check incomplete";
const ARRAY_EXHAUSTED: &str = "cannot allocate CBOR array, check incomplete";

#[allow(dead_code)]
fn encode(item: &Item, out: &mut Vec<u8>) {
    // Deterministic CBOR: the shortest head and a definite length.
    fn head(major: u8, n: u64, out: &mut Vec<u8>) {
        let bytes = n.to_be_bytes();
        let (info, tail): (u8, &[u8]) = match n {
            0..=23 => (n as u8, &[]),
            24..=0xff => (24, &bytes[7..]),
            0x100..=0xffff => (25, &bytes[6..]),
            0x1_0000..=0xffff_ffff => (26, &bytes[4..]),
            _ => (27, &bytes[..]),
        };
        out.push(major << 5 | info);
        out.extend_from_slice(tail);
    }
    let mut pending = vec![item];
    while let Some(item) = pending.pop() {
        match item {
            Uint(n) => head(0, *n, out),
            Bytes(b) => {
                head(2, b.len() as u64, out);
                out.extend_from_slice(b);
            }
            Text(t) => {
                head(3, t.len() as u64, out);
                out.extend_from_slice(t.as_bytes());
            }
            Array(items) => {
                head(4, items.len() as u64, out);
                pending.extend(items.iter().rev());
            }
        }
    }
}

fn decode(mut input: &[u8]) -> Checked<Item> {
    // Each frame holds a declared length and the children actually read.
    let mut arrays: Vec<(usize, Vec<Item>)> = Vec::new();
    'read: loop {
        let mut take = |n: u64| -> Checked<&[u8]> {
            let n = usize::try_from(n).ok().filter(|n| *n <= input.len()).ok_or("truncated input")?;
            let (head, rest) = input.split_at(n);
            input = rest;
            Ok(head)
        };
        let first = take(1)?[0];
        let n = match first & 31 {
            info @ 0..=23 => u64::from(info),
            info @ 24..=27 => {
                let width = 1usize << (info - 24);
                let mut bytes = [0u8; 8];
                bytes[8 - width..].copy_from_slice(take(width as u64)?);
                let n = u64::from_be_bytes(bytes);
                let least = [24, 0x100, 0x1_0000, 0x1_0000_0000][usize::from(info - 24)];
                if n < least {
                    return Err("an integer is not in its shortest form".into());
                }
                n
            }
            _ => return Err("indefinite or reserved length".into()),
        };
        let mut value = match first >> 5 {
            0 => Uint(n),
            2 => Bytes(take(n)?.to_vec()),
            3 => Text(String::from_utf8(take(n)?.to_vec()).map_err(|_| "text is not UTF-8")?),
            4 => {
                // Every child needs at least one byte. Never reserve from an unchecked count.
                let len = usize::try_from(n).ok().filter(|&n| n <= input.len()).ok_or("truncated input")?;
                if arrays.len() == DEPTH_LIMIT {
                    return Err(DEPTH_EXHAUSTED.into());
                }
                if len != 0 {
                    if arrays.try_reserve(1).is_err() {
                        drop(arrays); // Release the partial input before allocating the diagnostic.
                        return Err(ARRAY_EXHAUSTED.into());
                    }
                    arrays.push((len, Vec::new()));
                    continue;
                }
                Array(Vec::new())
            }
            _ => return Err("unsupported major type".into()),
        };
        while let Some((len, children)) = arrays.last_mut() {
            if children.try_reserve(1).is_err() {
                drop(arrays);
                return Err(ARRAY_EXHAUSTED.into());
            }
            children.push(value);
            if children.len() < *len {
                continue 'read;
            }
            value = Array(arrays.pop().unwrap().1);
        }
        return if input.is_empty() { Ok(value) } else { Err("trailing bytes".into()) };
    }
}

fn list(item: &Item) -> Checked<&[Item]> {
    match item {
        Array(items) => Ok(items),
        _ => Err("array expected".into()),
    }
}
