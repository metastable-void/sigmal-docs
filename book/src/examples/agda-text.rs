// Agda reads "\01" as one scalar. Escape the whole key when a raw spelling is unsafe.
fn agda_text(name: &str) -> String {
    use core::fmt::Write;
    if name
        .bytes()
        .all(|b| (b' '..=b'~').contains(&b) && !matches!(b, b'"' | b'\\'))
    {
        return format!("\"{name}\"");
    }
    let mut out = String::from("\"");
    for ch in name.chars() {
        write!(out, "\\x{:x}", u32::from(ch)).unwrap();
    }
    out.push('"');
    out
}
