// Deterministic CBOR items shared by the package and layout fixtures.
#[derive(Clone, Debug, PartialEq)]
enum Item {
    Uint(u64),
    Bytes(Vec<u8>),
    Text(String),
    Array(Vec<Item>),
}
#[allow(unused_imports)]
use Item::{Array, Bytes, Text, Uint};

type Checked<T> = Result<T, String>;
const DEPTH_LIMIT: u32 = 4096;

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
            items.iter().for_each(|i| encode(i, out));
        }
    }
}

fn decode(input: &[u8]) -> Checked<Item> {
    fn item(input: &mut &[u8], depth: u32) -> Checked<Item> {
        let mut take = |n: u64| -> Checked<&[u8]> {
            let n = usize::try_from(n).ok().filter(|n| *n <= input.len()).ok_or("truncated input")?;
            let (head, rest) = input.split_at(n);
            *input = rest;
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
        Ok(match first >> 5 {
            0 => Uint(n),
            2 => Bytes(take(n)?.to_vec()),
            3 => Text(String::from_utf8(take(n)?.to_vec()).map_err(|_| "text is not UTF-8")?),
            4 if depth == DEPTH_LIMIT => return Err("nesting limit reached".into()),
            4 => Array((0..n).map(|_| item(input, depth + 1)).collect::<Checked<_>>()?),
            _ => return Err("unsupported major type".into()),
        })
    }
    let mut rest = input;
    let value = item(&mut rest, 0)?;
    if rest.is_empty() { Ok(value) } else { Err("trailing bytes".into()) }
}

fn list(item: &Item) -> Checked<&[Item]> {
    match item {
        Array(items) => Ok(items),
        _ => Err("array expected".into()),
    }
}
