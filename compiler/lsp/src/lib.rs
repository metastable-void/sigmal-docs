// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! In-memory LSP state. The transport and any editor-specific setup live outside it.
use serde_json::{Value, json};
use sigmal::{
    Compiler, Diagnostic, ErrorKind, HighlightKind, Lookup, ProviderError, highlight,
    source_definition_at, source_definitions, source_root_at,
};
use std::collections::BTreeMap;
use std::io::{self, BufRead, Read, Write};

const MAX_HEADER: u64 = 8192;
const MAX_MESSAGE: usize = 16 * 1024 * 1024;

struct Document {
    text: String,
    version: i64,
}

fn unit_documents(value: &Value) -> Result<BTreeMap<String, String>, &'static str> {
    let units = value
        .as_object()
        .ok_or("unitDocuments must be a key-to-URI object")?;
    let mut mapping = BTreeMap::new();
    for (key, uri) in units {
        let uri = uri
            .as_str()
            .filter(|uri| !uri.is_empty())
            .ok_or("unitDocuments needs nonempty URIs")?;
        if matches!(key.as_str(), "std" | "machine") {
            return Err("reserved compile unit key");
        }
        mapping.insert(key.clone(), uri.into());
    }
    Ok(mapping)
}

#[derive(Default)]
pub struct Server {
    initialized: bool,
    shutdown: bool,
    exit_code: Option<i32>,
    documents: BTreeMap<String, Document>,
    unit_documents: BTreeMap<String, String>,
}

impl Server {
    pub fn exit_code(&self) -> Option<i32> {
        self.exit_code
    }

    pub fn handle(&mut self, message: Value) -> Vec<Value> {
        if message.get("method").is_none()
            && (message.get("result").is_some() || message.get("error").is_some())
        {
            return Vec::new();
        }
        if message.get("jsonrpc").and_then(Value::as_str) != Some("2.0") {
            return vec![error(
                message.get("id").cloned().unwrap_or(Value::Null),
                -32600,
                "Invalid Request",
            )];
        }
        let Some(method) = message.get("method").and_then(Value::as_str) else {
            return vec![error(
                message.get("id").cloned().unwrap_or(Value::Null),
                -32600,
                "Invalid Request",
            )];
        };
        let id = message.get("id").cloned();
        if matches!(
            method,
            "exit"
                | "initialized"
                | "textDocument/didOpen"
                | "textDocument/didChange"
                | "textDocument/didClose"
                | "textDocument/didSave"
                | "workspace/didChangeConfiguration"
                | "$/cancelRequest"
        ) && let Some(id) = &id
        {
            return vec![error(
                id.clone(),
                -32600,
                "Notification must not have an id",
            )];
        }
        if method == "exit" {
            self.exit_code = Some(if self.shutdown { 0 } else { 1 });
            return Vec::new();
        }
        if !self.initialized {
            if method == "initialize" {
                let Some(id) = id else {
                    return Vec::new();
                };
                let unit_documents = if let Some(units) = message
                    .get("params")
                    .and_then(|params| params.get("initializationOptions"))
                    .and_then(|options| options.get("unitDocuments"))
                    .filter(|units| !units.is_null())
                {
                    match unit_documents(units) {
                        Ok(mapping) => mapping,
                        Err(message) => return vec![error(id, -32602, message)],
                    }
                } else {
                    BTreeMap::new()
                };
                self.unit_documents = unit_documents;
                self.initialized = true;
                return vec![json!({
                    "jsonrpc": "2.0", "id": id,
                    "result": {"capabilities": {"textDocumentSync": 1,
                        "documentSymbolProvider": true,
                        "definitionProvider": true,
                        "semanticTokensProvider": {
                            "legend": {"tokenTypes": ["variable", "number", "string", "comment", "operator"],
                                       "tokenModifiers": []},
                            "full": true
                        }},
                               "serverInfo": {"name": "sigmal-lsp", "version": "0.1.0"}}
                })];
            }
            return id
                .map(|id| vec![error(id, -32002, "Server not initialized")])
                .unwrap_or_default();
        }
        if self.shutdown {
            return id
                .map(|id| vec![error(id, -32600, "Server is shutting down")])
                .unwrap_or_default();
        }
        match method {
            "initialize" => id
                .map(|id| vec![error(id, -32600, "Already initialized")])
                .unwrap_or_default(),
            "shutdown" => {
                let Some(id) = id else {
                    return Vec::new();
                };
                self.shutdown = true;
                vec![json!({"jsonrpc": "2.0", "id": id, "result": null})]
            }
            "workspace/didChangeConfiguration" => {
                let Some(units) = message
                    .get("params")
                    .and_then(|params| params.get("settings"))
                    .and_then(|settings| settings.get("unitDocuments"))
                    .filter(|units| !units.is_null())
                else {
                    return Vec::new();
                };
                match unit_documents(units) {
                    Ok(mapping) => {
                        self.unit_documents = mapping;
                        self.diagnostics_all()
                    }
                    Err(message) => vec![json!({"jsonrpc": "2.0", "method": "window/showMessage",
                                               "params": {"type": 1, "message": format!("sigmal-lsp unitDocuments: {message}")}})],
                }
            }
            "textDocument/didOpen" => {
                let Some(doc) = message.get("params").and_then(|p| p.get("textDocument")) else {
                    return Vec::new();
                };
                let (Some(uri), Some(text), Some(version)) = (
                    doc.get("uri").and_then(Value::as_str),
                    doc.get("text").and_then(Value::as_str),
                    doc.get("version").and_then(Value::as_i64),
                ) else {
                    return Vec::new();
                };
                self.documents.insert(
                    uri.into(),
                    Document {
                        text: text.into(),
                        version,
                    },
                );
                self.diagnostics_all()
            }
            "textDocument/didChange" => {
                let Some(params) = message.get("params") else {
                    return Vec::new();
                };
                let Some(doc) = params.get("textDocument") else {
                    return Vec::new();
                };
                let (Some(uri), Some(version)) = (
                    doc.get("uri").and_then(Value::as_str),
                    doc.get("version").and_then(Value::as_i64),
                ) else {
                    return Vec::new();
                };
                let Some(current) = self.documents.get_mut(uri) else {
                    return Vec::new();
                };
                if version <= current.version {
                    return Vec::new();
                }
                let Some(changes) = params.get("contentChanges").and_then(Value::as_array) else {
                    return Vec::new();
                };
                if changes.is_empty()
                    || changes
                        .iter()
                        .any(|change| change.get("range").is_some_and(|range| !range.is_null()))
                {
                    return Vec::new();
                }
                let Some(text) = changes
                    .last()
                    .and_then(|change| change.get("text"))
                    .and_then(Value::as_str)
                else {
                    return Vec::new();
                };
                current.text = text.into();
                current.version = version;
                self.diagnostics_all()
            }
            "textDocument/didClose" => {
                let Some(uri) = message
                    .get("params")
                    .and_then(|p| p.get("textDocument"))
                    .and_then(|d| d.get("uri"))
                    .and_then(Value::as_str)
                else {
                    return Vec::new();
                };
                self.documents.remove(uri);
                let mut messages = vec![
                    json!({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics",
                            "params": {"uri": uri, "diagnostics": []}}),
                ];
                messages.extend(self.diagnostics_all());
                messages
            }
            "textDocument/semanticTokens/full" => {
                let Some(id) = id else {
                    return Vec::new();
                };
                let Some(uri) = message
                    .get("params")
                    .and_then(|p| p.get("textDocument"))
                    .and_then(|d| d.get("uri"))
                    .and_then(Value::as_str)
                else {
                    return vec![error(id, -32602, "Missing document URI")];
                };
                let result = self
                    .documents
                    .get(uri)
                    .map(|document| json!({"data": semantic_tokens(&document.text)}));
                vec![json!({"jsonrpc": "2.0", "id": id, "result": result})]
            }
            "textDocument/documentSymbol" => {
                let Some(id) = id else {
                    return Vec::new();
                };
                let Some(uri) = message
                    .get("params")
                    .and_then(|p| p.get("textDocument"))
                    .and_then(|d| d.get("uri"))
                    .and_then(Value::as_str)
                else {
                    return vec![error(id, -32602, "Missing document URI")];
                };
                let result = self.documents.get(uri).map(|document| {
                    source_definitions(&document.text)
                        .unwrap_or_default()
                        .into_iter()
                        .map(|symbol| {
                            let name = if symbol.name.trim().is_empty() {
                                format!("`{}`", symbol.name)
                            } else {
                                symbol.name
                            };
                            json!({"name": name, "kind": 13,
                                   "location": {"uri": uri,
                                                "range": {"start": position(&document.text, symbol.span.start),
                                                          "end": position(&document.text, symbol.span.end)}}})
                        })
                        .collect::<Vec<_>>()
                });
                vec![json!({"jsonrpc": "2.0", "id": id, "result": result})]
            }
            "textDocument/definition" => {
                let Some(id) = id else {
                    return Vec::new();
                };
                let Some(uri) = message
                    .get("params")
                    .and_then(|p| p.get("textDocument"))
                    .and_then(|d| d.get("uri"))
                    .and_then(Value::as_str)
                else {
                    return vec![error(id, -32602, "Missing document URI")];
                };
                let Some(cursor) = message.get("params").and_then(|p| p.get("position")) else {
                    return vec![error(id, -32602, "Missing position")];
                };
                if cursor.get("line").and_then(Value::as_u64).is_none()
                    || cursor.get("character").and_then(Value::as_u64).is_none()
                {
                    return vec![error(id, -32602, "Invalid position")];
                }
                let result = self.documents.get(uri).and_then(|document| {
                    let byte = byte_offset(&document.text, cursor)?;
                    if let Some(span) = source_definition_at(&document.text, byte).ok().flatten() {
                        return Some(json!({"uri": uri, "range": {
                            "start": position(&document.text, span.start),
                            "end": position(&document.text, span.end)}}));
                    }
                    let key = source_root_at(&document.text, byte).ok().flatten()?;
                    let target = self.unit_documents.get(&key)?;
                    Some(json!({"uri": target, "range": {
                        "start": {"line": 0, "character": 0},
                        "end": {"line": 0, "character": 0}}}))
                });
                vec![json!({"jsonrpc": "2.0", "id": id, "result": result})]
            }
            "initialized" | "textDocument/didSave" | "$/cancelRequest" => Vec::new(),
            _ => id
                .map(|id| vec![error(id, -32601, "Method not found")])
                .unwrap_or_default(),
        }
    }

    fn diagnostics_all(&self) -> Vec<Value> {
        let mut ids = BTreeMap::<&str, String>::new();
        for uri in self.unit_documents.values() {
            if !ids.contains_key(uri.as_str()) {
                ids.insert(uri, format!("unit:{}", ids.len()));
            }
        }
        let by_id: BTreeMap<&str, &str> = ids
            .iter()
            .filter(|(uri, _)| self.documents.contains_key(**uri))
            .map(|(uri, id)| (id.as_str(), *uri))
            .collect();
        let mut diagnostics: BTreeMap<&str, Vec<Value>> = self
            .documents
            .keys()
            .map(|uri| (uri.as_str(), Vec::new()))
            .collect();
        // shortcut: recheck every open entry on the protocol thread; add dependency tracking when edits block the editor.
        for (uri, document) in &self.documents {
            let result = Compiler::new().check_with(
                document.text.as_bytes(),
                ids.get(uri.as_str()).map(String::as_str),
                |query, offer| match query {
                    Lookup::Text(key) => self
                        .unit_documents
                        .get(key)
                        .filter(|uri| self.documents.contains_key(*uri))
                        .and_then(|uri| ids.get(uri.as_str()))
                        .map(|id| offer(id.as_bytes()))
                        .unwrap_or(Err(ProviderError::Missing)),
                    Lookup::Read(id) => by_id
                        .get(id)
                        .and_then(|uri| self.documents.get(*uri))
                        .map(|document| offer(document.text.as_bytes()))
                        .unwrap_or(Err(ProviderError::Failed)),
                    _ => Err(ProviderError::Missing),
                },
            );
            let Err(diagnostic) = result else { continue };
            if let Some(target) = diagnostic.unit.as_deref().and_then(|id| by_id.get(id)) {
                let target_document = &self.documents[*target];
                let value = lsp_diagnostic(&target_document.text, diagnostic);
                let bucket = diagnostics.entry(target).or_default();
                if !bucket.contains(&value) {
                    bucket.push(value);
                }
                if *target != uri {
                    let note = json!({"range": {"start": {"line": 0, "character": 0},
                                                  "end": {"line": 0, "character": 0}},
                                      "severity": 3, "source": "sigmal",
                                      "message": format!("dependency {target} failed to check")});
                    diagnostics.entry(uri.as_str()).or_default().push(note);
                }
            } else {
                let value = if diagnostic.unit.is_some() {
                    lsp_diagnostic(
                        &document.text,
                        Diagnostic {
                            span: 0..0,
                            message: format!("dependency failed to check: {diagnostic}"),
                            ..diagnostic
                        },
                    )
                } else {
                    lsp_diagnostic(&document.text, diagnostic)
                };
                let bucket = diagnostics.entry(uri.as_str()).or_default();
                if !bucket.contains(&value) {
                    bucket.push(value);
                }
            }
        }
        diagnostics
            .into_iter()
            .map(|(uri, diagnostics)| {
                json!({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics",
                       "params": {"uri": uri, "version": self.documents[uri].version,
                                  "diagnostics": diagnostics}})
            })
            .collect()
    }
}

fn error(id: Value, code: i32, message: &str) -> Value {
    json!({"jsonrpc": "2.0", "id": id, "error": {"code": code, "message": message}})
}

fn lsp_diagnostic(text: &str, diagnostic: Diagnostic) -> Value {
    let severity = if diagnostic.kind == ErrorKind::InputMissing {
        3
    } else {
        1
    };
    let start = position(text, diagnostic.span.start);
    let end = position(text, diagnostic.span.end.max(diagnostic.span.start));
    json!({"range": {"start": start, "end": end}, "severity": severity,
           "source": "sigmal", "message": diagnostic.message})
}

// LSP counts UTF-16 units and treats CRLF as one line ending.
fn position(text: &str, byte: usize) -> Value {
    let mut line = 0u32;
    let mut character = 0u32;
    let mut chars = text.char_indices().peekable();
    let byte = byte.min(text.len());
    while let Some((offset, c)) = chars.next() {
        if offset >= byte || offset + c.len_utf8() > byte {
            break;
        }
        match c {
            '\r' => {
                if let Some(&(next_offset, '\n')) = chars.peek() {
                    if byte <= next_offset {
                        break;
                    }
                    chars.next();
                }
                line = line.saturating_add(1);
                character = 0;
            }
            '\n' => {
                line = line.saturating_add(1);
                character = 0;
            }
            _ => character = character.saturating_add(c.len_utf16() as u32),
        }
    }
    json!({"line": line, "character": character})
}

fn byte_offset(text: &str, position: &Value) -> Option<usize> {
    let line = position.get("line")?.as_u64()?;
    let character = position.get("character")?.as_u64()?;
    let mut current_line = 0u64;
    let mut current_character = 0u64;
    let mut chars = text.char_indices().peekable();
    while let Some((byte, c)) = chars.next() {
        if current_line == line
            && (character <= current_character
                || matches!(c, '\r' | '\n')
                || character < current_character + c.len_utf16() as u64)
        {
            return Some(byte);
        }
        match c {
            '\r' => {
                if chars.peek().is_some_and(|&(_, next)| next == '\n') {
                    chars.next();
                }
                current_line += 1;
                current_character = 0;
            }
            '\n' => {
                current_line += 1;
                current_character = 0;
            }
            _ => current_character += c.len_utf16() as u64,
        }
    }
    (current_line == line).then_some(text.len())
}

fn semantic_tokens(text: &str) -> Vec<u32> {
    let mut encoder = TokenEncoder::default();
    for token in highlight(text) {
        encoder.walk(text, token.span.start, None);
        let kind = match token.kind {
            HighlightKind::Variable => 0,
            HighlightKind::Number => 1,
            HighlightKind::String => 2,
            HighlightKind::Comment => 3,
            HighlightKind::Operator => 4,
        };
        encoder.walk(text, token.span.end, Some(kind));
    }
    encoder.data
}

#[derive(Default)]
struct TokenEncoder {
    byte: usize,
    line: u32,
    character: u32,
    last_line: u32,
    last_character: u32,
    data: Vec<u32>,
}

impl TokenEncoder {
    fn piece(&mut self, line: u32, start: u32, length: u32, kind: u32) {
        if length == 0 {
            return;
        }
        let delta_line = line - self.last_line;
        let delta_start = if delta_line == 0 {
            start - self.last_character
        } else {
            start
        };
        self.data
            .extend_from_slice(&[delta_line, delta_start, length, kind, 0]);
        self.last_line = line;
        self.last_character = start;
    }

    fn walk(&mut self, text: &str, end: usize, kind: Option<u32>) {
        let mut start_line = self.line;
        let mut start_character = self.character;
        let mut length = 0;
        let mut chars = text[self.byte..end].chars().peekable();
        while let Some(c) = chars.next() {
            if c == '\r' || c == '\n' {
                if let Some(kind) = kind {
                    self.piece(start_line, start_character, length, kind);
                }
                if c == '\r' && chars.peek() == Some(&'\n') {
                    chars.next();
                }
                self.line += 1;
                self.character = 0;
                start_line = self.line;
                start_character = 0;
                length = 0;
            } else {
                let units = c.len_utf16() as u32;
                self.character += units;
                length += units;
            }
        }
        if let Some(kind) = kind {
            self.piece(start_line, start_character, length, kind);
        }
        self.byte = end;
    }
}

pub fn read_frame(reader: &mut impl BufRead) -> io::Result<Option<Vec<u8>>> {
    let mut length = None;
    let mut saw_length = false;
    let mut saw_header = false;
    let mut remaining = MAX_HEADER;
    loop {
        let mut line = String::new();
        let bytes = reader.take(remaining + 1).read_line(&mut line)?;
        if bytes == 0 && !saw_header {
            return Ok(None);
        }
        if bytes == 0 || bytes as u64 > remaining || !line.ends_with('\n') {
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "incomplete LSP header",
            ));
        }
        remaining -= bytes as u64;
        saw_header = true;
        if line == "\r\n" || line == "\n" {
            break;
        }
        if let Some((name, value)) = line.trim_end_matches(['\r', '\n']).split_once(':')
            && name.eq_ignore_ascii_case("Content-Length")
        {
            let value = value.trim();
            if saw_length || value.is_empty() || !value.bytes().all(|b| b.is_ascii_digit()) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "invalid Content-Length",
                ));
            }
            saw_length = true;
            length = Some(value.parse::<usize>().map_err(|_| {
                io::Error::new(io::ErrorKind::InvalidData, "invalid Content-Length")
            })?);
        }
    }
    let length = length.filter(|&n| n <= MAX_MESSAGE).ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            "missing or excessive Content-Length",
        )
    })?;
    let mut body = vec![0; length];
    reader.read_exact(&mut body)?;
    Ok(Some(body))
}

pub fn write_frame(writer: &mut impl Write, message: &Value) -> io::Result<()> {
    let body = serde_json::to_vec(message)?;
    write!(writer, "Content-Length: {}\r\n\r\n", body.len())?;
    writer.write_all(&body)?;
    writer.flush()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    #[test]
    fn positions_count_utf16_and_each_kind_of_line_ending() {
        let text = "a😀\r\né\rZ\n";
        for (byte, line, character) in [
            (0, 0, 0),
            (1, 0, 1),
            (3, 0, 1),
            (5, 0, 3),
            (6, 0, 3),
            (7, 1, 0),
            (9, 1, 1),
            (10, 2, 0),
            (11, 2, 1),
            (12, 3, 0),
        ] {
            assert_eq!(
                position(text, byte),
                json!({"line": line, "character": character})
            );
        }
        assert_eq!(position(text, 100), json!({"line": 3, "character": 0}));
    }

    #[test]
    fn semantic_tokens_split_lines_and_count_utf16() {
        let source = "\u{feff}α\r\n\"😀\r\né\";\r+ 0x10";
        assert_eq!(
            semantic_tokens(source),
            [
                0, 1, 1, 0, 0, // α after the BOM
                1, 0, 3, 2, 0, // opening quote and astral symbol
                1, 0, 2, 2, 0, // rest of the string after CRLF
                1, 0, 1, 4, 0, // operator after lone CR
                0, 2, 4, 1, 0, // numeral on the same line
            ]
        );
        assert_eq!(
            semantic_tokens("::[x\r\ny]::\rz"),
            [0, 0, 4, 3, 0, 1, 0, 4, 3, 0, 1, 0, 1, 0, 0]
        );
        assert_eq!(
            semantic_tokens("a=0b102;\r\nb=1"),
            [
                0, 0, 1, 0, 0, 0, 1, 1, 4, 0, 1, 0, 1, 0, 0, 0, 1, 1, 4, 0, 0, 1, 1, 1, 0
            ]
        );
        assert_eq!(semantic_tokens("0b2\rx"), [1, 0, 1, 0, 0]);
        assert_eq!(semantic_tokens("\u{7}\u{2028}x"), [0, 2, 1, 0, 0]);
    }

    #[test]
    fn document_symbols_use_parsed_names_and_utf16_ranges() {
        let mut server = Server::default();
        let initialized = server.handle(json!({"jsonrpc": "2.0", "id": 1, "method": "initialize"}));
        assert_eq!(
            initialized[0]["result"]["capabilities"]["documentSymbolProvider"],
            true
        );
        let source = "\u{feff}α = 1;\r:: 😀\n`two words` = 2;\n`` = 3;\n`  ` = 4;\n`😀` = 5;\n_ = 6;\n@{ .std.core.TextSym \"dynamic\" } = 7;\nα";
        server.handle(json!({"jsonrpc": "2.0", "method": "textDocument/didOpen",
            "params": {"textDocument": {"uri": "mem://unit", "version": 1, "text": source}}}));
        let request = || {
            json!({"jsonrpc": "2.0", "id": 2,
            "method": "textDocument/documentSymbol",
            "params": {"textDocument": {"uri": "mem://unit"}}})
        };
        let reply = server.handle(request());
        let symbols = reply[0]["result"].as_array().unwrap();
        assert_eq!(symbols.len(), 5);
        assert_eq!(symbols[0]["name"], "α");
        assert_eq!(symbols[0]["kind"], 13);
        assert_eq!(
            symbols[0]["location"],
            json!({
                "uri": "mem://unit", "range": {
                    "start": {"line": 0, "character": 1},
                    "end": {"line": 0, "character": 2}
                }
            })
        );
        assert_eq!(symbols[1]["name"], "two words");
        assert_eq!(
            symbols[1]["location"]["range"],
            json!({
                "start": {"line": 2, "character": 0}, "end": {"line": 2, "character": 11}
            })
        );
        assert_eq!(symbols[2]["name"], "``");
        assert_eq!(symbols[3]["name"], "`  `");
        assert_eq!(symbols[4]["name"], "😀");
        assert_eq!(
            symbols[4]["location"]["range"]["end"],
            json!({"line": 5, "character": 4})
        );

        server.handle(json!({"jsonrpc": "2.0", "method": "textDocument/didChange",
            "params": {"textDocument": {"uri": "mem://unit", "version": 2},
                       "contentChanges": [{"text": "α = ("}]}}));
        assert_eq!(server.handle(request())[0]["result"], json!([]));
        server.handle(json!({"jsonrpc": "2.0", "method": "textDocument/didChange",
            "params": {"textDocument": {"uri": "mem://unit", "version": 3},
                       "contentChanges": [{"text": "α = 1; r = &{ x = 2; }; `semi;key` = 3; bad = ("}]}}));
        let symbols = server.handle(request())[0]["result"]
            .as_array()
            .unwrap()
            .clone();
        assert_eq!(
            symbols
                .iter()
                .map(|s| s["name"].as_str().unwrap())
                .collect::<Vec<_>>(),
            ["α", "r", "semi;key"]
        );
        server.handle(json!({"jsonrpc": "2.0", "method": "textDocument/didChange",
            "params": {"textDocument": {"uri": "mem://unit", "version": 4},
                       "contentChanges": [{"text": "α = 1; broken = \""}]}}));
        assert_eq!(server.handle(request())[0]["result"][0]["name"], "α");
        server.handle(json!({"jsonrpc": "2.0", "method": "textDocument/didClose",
            "params": {"textDocument": {"uri": "mem://unit"}}}));
        assert_eq!(server.handle(request())[0]["result"], Value::Null);
    }

    #[test]
    fn definition_follows_only_mapped_text_roots() {
        let mut server = Server::default();
        let entry =
            "x = \"😀\"; value = .math; r = value.math; direct = .@{ .std.core.TextSym \"math\" };";
        let initialized = server.handle(json!({"jsonrpc": "2.0", "id": 1, "method": "initialize",
            "params": {"initializationOptions": {"unitDocuments": {"math": "memory:math"}}}}));
        assert_eq!(
            initialized[0]["result"]["capabilities"]["definitionProvider"],
            true
        );
        for (uri, text) in [("memory:math", "42"), ("memory:entry", entry)] {
            server.handle(json!({"jsonrpc": "2.0", "method": "textDocument/didOpen",
                "params": {"textDocument": {"uri": uri, "version": 1, "text": text}}}));
        }
        let request = |character| {
            json!({"jsonrpc": "2.0", "id": 2,
            "method": "textDocument/definition", "params": {
                "textDocument": {"uri": "memory:entry"},
                "position": {"line": 0, "character": character}}})
        };
        assert_eq!(
            server.handle(request(19))[0]["result"],
            json!({
                "uri": "memory:math", "range": {
                    "start": {"line": 0, "character": 0},
                    "end": {"line": 0, "character": 0}}
            })
        );
        assert_eq!(server.handle(request(37))[0]["result"], Value::Null);
        let direct = entry[..entry.find(".@{").unwrap()].encode_utf16().count();
        assert_eq!(
            server.handle(request(direct))[0]["result"]["uri"],
            "memory:math"
        );
        let constructor = entry[..entry.find("TextSym").unwrap()]
            .encode_utf16()
            .count();
        let literal = entry[..entry.rfind("\"math\"").unwrap()]
            .encode_utf16()
            .count();
        assert_eq!(
            server.handle(request(constructor))[0]["result"],
            Value::Null
        );
        assert_eq!(server.handle(request(literal))[0]["result"], Value::Null);
        let invalid = server.handle(json!({"jsonrpc": "2.0", "id": 3,
            "method": "textDocument/definition", "params": {
                "textDocument": {"uri": "memory:entry"},
                "position": {"line": -1, "character": 0}}}));
        assert_eq!(invalid[0]["error"]["code"], -32602);
        server.handle(json!({"jsonrpc": "2.0", "method": "textDocument/didClose",
            "params": {"textDocument": {"uri": "memory:math"}}}));
        assert_eq!(
            server.handle(request(19))[0]["result"]["uri"],
            "memory:math"
        );
    }

    #[test]
    fn definition_uses_lexical_spans_and_utf16_positions() {
        let mut server = Server::default();
        server.handle(json!({"jsonrpc": "2.0", "id": 1, "method": "initialize"}));
        let text = ":: heading\r\nnote = \"😀\"; x = 1; y = x;";
        server.handle(json!({"jsonrpc": "2.0", "method": "textDocument/didOpen",
            "params": {"textDocument": {"uri": "memory:entry", "version": 1, "text": text}}}));
        let byte = text.rfind("= x;").unwrap() + 2;
        let line_start = text.find("note").unwrap();
        let character = text[line_start..byte].encode_utf16().count();
        assert_eq!(
            byte_offset(text, &json!({"line": 1, "character": character})),
            Some(byte)
        );
        assert!(source_definition_at(text, byte).unwrap().is_some());
        let request = |character| {
            json!({"jsonrpc": "2.0", "id": 2,
            "method": "textDocument/definition", "params": {
                "textDocument": {"uri": "memory:entry"},
                "position": {"line": 1, "character": character}}})
        };
        assert_eq!(
            server.handle(request(character))[0]["result"],
            json!({
                "uri": "memory:entry", "range": {
                    "start": {"line": 1, "character": 13},
                    "end": {"line": 1, "character": 14}}
            })
        );
        assert_eq!(
            server.handle(request(character + 1))[0]["result"],
            Value::Null
        );

        let text = r"N = .std.core.Nat; f = \ (n : N) -> N = ^ n { Zero => 0; S k => f k; };";
        server.handle(json!({"jsonrpc": "2.0", "method": "textDocument/didChange",
            "params": {"textDocument": {"uri": "memory:entry", "version": 2},
                "contentChanges": [{"text": text}]}}));
        let use_at = text.find("f k").unwrap();
        let definition = text.find("f =").unwrap();
        assert_eq!(
            server.handle(json!({"jsonrpc": "2.0", "id": 3,
                "method": "textDocument/definition", "params": {
                    "textDocument": {"uri": "memory:entry"},
                    "position": {"line": 0, "character": use_at}}}))[0]["result"],
            json!({"uri": "memory:entry", "range": {
                "start": {"line": 0, "character": definition},
                "end": {"line": 0, "character": definition + 1}}})
        );

        let text = "r = &{ a = 1; }; s = r; s.a";
        server.handle(json!({"jsonrpc": "2.0", "method": "textDocument/didChange",
            "params": {"textDocument": {"uri": "memory:entry", "version": 3},
                "contentChanges": [{"text": text}]}}));
        let field = text.find("a = 1").unwrap();
        let projection = text.rfind(".a").unwrap() + 1;
        assert_eq!(
            server.handle(json!({"jsonrpc": "2.0", "id": 4,
                "method": "textDocument/definition", "params": {
                    "textDocument": {"uri": "memory:entry"},
                    "position": {"line": 0, "character": projection}}}))[0]["result"],
            json!({"uri": "memory:entry", "range": {
                "start": {"line": 0, "character": field},
                "end": {"line": 0, "character": field + 1}}})
        );
    }

    #[test]
    fn byte_offsets_follow_utf16_and_line_endings() {
        let text = "a😀\r\né\rZ\n";
        assert_eq!(
            byte_offset(text, &json!({"line": 0, "character": 1})),
            Some(1)
        );
        assert_eq!(
            byte_offset(text, &json!({"line": 0, "character": 2})),
            Some(1)
        );
        assert_eq!(
            byte_offset(text, &json!({"line": 0, "character": 9})),
            Some(5)
        );
        assert_eq!(
            byte_offset(text, &json!({"line": 1, "character": 0})),
            Some(7)
        );
        assert_eq!(
            byte_offset(text, &json!({"line": 2, "character": 0})),
            Some(10)
        );
        assert_eq!(byte_offset(text, &json!({"line": 4, "character": 0})), None);
    }

    #[test]
    fn semantic_token_request_reads_open_document_and_returns_null_after_close() {
        let mut server = Server::default();
        let init = server.handle(json!({"jsonrpc":"2.0","id":1,"method":"initialize"}));
        assert_eq!(
            init[0]["result"]["capabilities"]["semanticTokensProvider"]["full"],
            true
        );
        server.handle(
            json!({"jsonrpc":"2.0","method":"textDocument/didOpen","params":{
            "textDocument":{"uri":"memory:highlight","version":1,"text":"x = 2;"}}}),
        );
        let tokens = server.handle(json!({"jsonrpc":"2.0","id":2,
            "method":"textDocument/semanticTokens/full","params":{
                "textDocument":{"uri":"memory:highlight"}}}));
        assert_eq!(
            tokens[0]["result"]["data"],
            json!([0, 0, 1, 0, 0, 0, 2, 1, 4, 0, 0, 2, 1, 1, 0])
        );
        assert!(
            server
                .handle(json!({"jsonrpc":"2.0",
            "method":"textDocument/semanticTokens/full","params":{
                "textDocument":{"uri":"memory:highlight"}}}))
                .is_empty()
        );
        server.handle(
            json!({"jsonrpc":"2.0","method":"textDocument/didClose","params":{
            "textDocument":{"uri":"memory:highlight"}}}),
        );
        let closed = server.handle(json!({"jsonrpc":"2.0","id":3,
            "method":"textDocument/semanticTokens/full","params":{
                "textDocument":{"uri":"memory:highlight"}}}));
        assert_eq!(closed[0]["result"], Value::Null);
    }

    #[test]
    fn open_unit_mapping_routes_errors_and_refreshes_importers() {
        let mut server = Server::default();
        server.handle(json!({"jsonrpc": "2.0", "id": 1, "method": "initialize",
        "params": {"initializationOptions": {"unitDocuments": {
            "lib": "memory:lib"
        }}}}));
        let open = |uri: &str, version, text: &str| {
            json!({"jsonrpc": "2.0",
            "method": "textDocument/didOpen", "params": {"textDocument": {
                "uri": uri, "version": version, "text": text}}})
        };
        let change = |uri: &str, version, text: &str| {
            json!({"jsonrpc": "2.0",
            "method": "textDocument/didChange", "params": {
                "textDocument": {"uri": uri, "version": version},
                "contentChanges": [{"text": text}]}})
        };
        let for_uri = |messages: Vec<Value>, uri: &str| -> Value {
            messages
                .into_iter()
                .find(|message| message["params"]["uri"] == uri)
                .unwrap()["params"]["diagnostics"]
                .clone()
        };
        let missing = for_uri(
            server.handle(open("memory:entry", 1, ".lib")),
            "memory:entry",
        );
        assert_eq!(missing[0]["severity"], 3);

        let messages = server.handle(open("memory:lib", 1, "x = 1;\ny ="));
        let importer = for_uri(messages.clone(), "memory:entry");
        let producer = for_uri(messages, "memory:lib");
        assert_eq!(importer[0]["severity"], 3);
        assert_eq!(
            importer[0]["message"],
            "dependency memory:lib failed to check"
        );
        assert_eq!(importer[0]["range"]["start"]["line"], 0);
        assert_eq!(producer[0]["severity"], 1);
        assert_eq!(producer[0]["range"]["start"]["line"], 1);
        assert_eq!(producer.as_array().unwrap().len(), 1);

        let fixed = server.handle(change("memory:lib", 2, "7"));
        assert!(
            for_uri(fixed.clone(), "memory:entry")
                .as_array()
                .unwrap()
                .is_empty()
        );
        assert!(for_uri(fixed, "memory:lib").as_array().unwrap().is_empty());

        let closed = server.handle(json!({"jsonrpc": "2.0",
            "method": "textDocument/didClose", "params": {
                "textDocument": {"uri": "memory:lib"}}}));
        assert!(
            closed[0]["params"]["diagnostics"]
                .as_array()
                .unwrap()
                .is_empty()
        );
        let missing = for_uri(closed, "memory:entry");
        assert_eq!(missing[0]["severity"], 3);
    }

    #[test]
    fn changed_configuration_updates_imports_atomically() {
        let mut server = Server::default();
        server.handle(json!({"jsonrpc": "2.0", "id": 1, "method": "initialize"}));
        let open = |uri: &str, text: &str| {
            json!({"jsonrpc": "2.0", "method": "textDocument/didOpen",
                   "params": {"textDocument": {"uri": uri, "version": 1, "text": text}}})
        };
        server.handle(open("memory:lib", "7"));
        server.handle(open("memory:entry", ".lib"));
        let update = |units| {
            json!({"jsonrpc": "2.0", "method": "workspace/didChangeConfiguration",
                   "params": {"settings": {"unitDocuments": units}}})
        };
        let diagnostics = |messages: Vec<Value>| {
            messages
                .into_iter()
                .find(|message| message["params"]["uri"] == "memory:entry")
                .unwrap()["params"]["diagnostics"]
                .clone()
        };
        assert!(
            diagnostics(server.handle(update(json!({"lib": "memory:lib"}))))
                .as_array()
                .unwrap()
                .is_empty()
        );
        server.handle(open("memory:lib2", "x ="));
        let changed = server.handle(update(json!({"lib": "memory:lib2"})));
        assert_eq!(
            diagnostics(changed.clone())[0]["message"],
            "dependency memory:lib2 failed to check"
        );
        assert!(
            changed
                .iter()
                .find(|message| message["params"]["uri"] == "memory:lib")
                .unwrap()["params"]["diagnostics"]
                .as_array()
                .unwrap()
                .is_empty()
        );
        let invalid = server.handle(update(json!({"lib": "memory:other", "std": "memory:x"})));
        assert_eq!(invalid.len(), 1);
        assert_eq!(invalid[0]["method"], "window/showMessage");
        assert_eq!(server.unit_documents["lib"], "memory:lib2");
        assert!(
            server
                .handle(
                    json!({"jsonrpc": "2.0", "method": "workspace/didChangeConfiguration",
                           "params": {"settings": null}})
                )
                .is_empty()
        );
        assert!(
            server
                .handle(
                    json!({"jsonrpc": "2.0", "method": "workspace/didChangeConfiguration",
                           "params": {"settings": {}}})
                )
                .is_empty()
        );
        assert!(server.handle(update(Value::Null)).is_empty());
        assert_eq!(server.unit_documents["lib"], "memory:lib2");
        assert_eq!(
            diagnostics(server.handle(update(json!({}))))[0]["severity"],
            3
        );
        assert!(server.unit_documents.is_empty());
    }

    #[test]
    fn aliases_share_a_unit_and_its_entry_detects_cycles() {
        let mut server = Server::default();
        let invalid = server.handle(json!({"jsonrpc": "2.0", "id": 1,
            "method": "initialize", "params": {"initializationOptions": {
                "unitDocuments": {"left": "memory:unit", "std": "memory:other"}}}}));
        assert_eq!(invalid[0]["error"]["code"], -32602);
        server.handle(json!({"jsonrpc": "2.0", "id": 2, "method": "initialize",
        "params": {"initializationOptions": {"unitDocuments": {
            "left": "memory:unit", "right": "memory:unit"
        }}}}));
        let open = |uri: &str, text: &str| {
            json!({"jsonrpc": "2.0",
            "method": "textDocument/didOpen", "params": {"textDocument": {
                "uri": uri, "version": 1, "text": text}}})
        };
        server.handle(open("memory:unit", "k = @{}; k"));
        let checked = server.handle(open(
            "memory:entry",
            "r = &{ @{ .left } = 7; }; _ = .left; r.@{ .right }",
        ));
        assert!(checked.iter().all(|message| {
            message["params"]["diagnostics"]
                .as_array()
                .unwrap()
                .is_empty()
        }));
        let repeated = server.handle(json!({"jsonrpc": "2.0", "id": 3,
            "method": "initialize", "params": {}}));
        assert_eq!(repeated[0]["error"]["code"], -32600);
        let standard = server.handle(open("memory:std", ".std.core.prelude.Nat"));
        assert!(standard.iter().all(|message| {
            message["params"]["diagnostics"]
                .as_array()
                .unwrap()
                .is_empty()
        }));

        let mut cycle = Server::default();
        cycle.handle(json!({"jsonrpc": "2.0", "id": 1, "method": "initialize",
        "params": {"initializationOptions": {"unitDocuments": {
            "self": "memory:unit"
        }}}}));
        let diagnosed = cycle.handle(open("memory:unit", ".self"));
        assert!(
            diagnosed[0]["params"]["diagnostics"][0]["message"]
                .as_str()
                .unwrap()
                .contains("cycle")
        );

        let mut mutual = Server::default();
        mutual.handle(json!({"jsonrpc": "2.0", "id": 1, "method": "initialize",
        "params": {"initializationOptions": {"unitDocuments": {
            "a": "memory:a", "b": "memory:b"
        }}}}));
        mutual.handle(open("memory:a", ".b"));
        let diagnosed = mutual.handle(open("memory:b", "\n\n.a"));
        for (uri, line) in [("memory:a", 0), ("memory:b", 2)] {
            let message = diagnosed
                .iter()
                .find(|message| message["params"]["uri"] == uri)
                .unwrap();
            assert!(
                message["params"]["diagnostics"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|diagnostic| diagnostic["severity"] == 1
                        && diagnostic["range"]["start"]["line"] == line),
                "{uri}: {message}"
            );
        }

        let mut nullable = Server::default();
        let initialized = nullable.handle(json!({"jsonrpc": "2.0", "id": 1,
            "method": "initialize", "params": {"initializationOptions": {
                "unitDocuments": null}}}));
        assert!(initialized[0]["result"].is_object());
    }

    #[test]
    fn highlighting_handles_partial_unicode_and_comment_edits() {
        for source in ["\\é", "\\😀", "::[😀", "`é", "0x😀", "\"😀\r\nx"] {
            for end in source.char_indices().map(|(i, _)| i).chain([source.len()]) {
                let text = &source[..end];
                let spans = highlight(text);
                let mut previous = 0;
                for token in spans {
                    assert!(token.span.start >= previous);
                    assert!(token.span.end <= text.len());
                    assert!(text.is_char_boundary(token.span.start));
                    assert!(text.is_char_boundary(token.span.end));
                    previous = token.span.end;
                }
                semantic_tokens(text);
            }
        }
    }

    #[test]
    fn messages_are_framed_by_bytes_and_read_in_sequence() {
        let first = json!({"jsonrpc": "2.0", "id": "é", "method": "initialize"});
        let second = json!({"jsonrpc": "2.0", "id": 2, "method": "shutdown"});
        let mut wire = Vec::new();
        write_frame(&mut wire, &first).unwrap();
        write_frame(&mut wire, &second).unwrap();
        let mut reader = Cursor::new(wire);
        assert_eq!(
            serde_json::from_slice::<Value>(&read_frame(&mut reader).unwrap().unwrap()).unwrap(),
            first
        );
        assert_eq!(
            serde_json::from_slice::<Value>(&read_frame(&mut reader).unwrap().unwrap()).unwrap(),
            second
        );
        assert!(read_frame(&mut reader).unwrap().is_none());

        let mut incomplete = Cursor::new(b"Content-Length: 4\r\n\r\n{}".as_slice());
        assert_eq!(
            read_frame(&mut incomplete).unwrap_err().kind(),
            io::ErrorKind::UnexpectedEof
        );
        let mut no_length = Cursor::new(
            b"Content-Type: application/vscode-jsonrpc; charset=utf-8\r\n\r\n".as_slice(),
        );
        assert_eq!(
            read_frame(&mut no_length).unwrap_err().kind(),
            io::ErrorKind::InvalidData
        );
        let mut duplicate = Cursor::new(
            b"Content-Length: 99999999999999999999\r\nContent-Length: 2\r\n\r\n{}".as_slice(),
        );
        assert_eq!(
            read_frame(&mut duplicate).unwrap_err().kind(),
            io::ErrorKind::InvalidData
        );
    }

    #[test]
    fn open_change_and_close_publish_versioned_diagnostics() {
        let mut server = Server::default();
        let before = server.handle(json!({"jsonrpc": "2.0", "id": "a", "method": "test"}));
        assert_eq!(before[0]["error"]["code"], -32002);
        assert_eq!(before[0]["id"], "a");
        let init = server.handle(json!({"jsonrpc": "2.0", "id": 1, "method": "initialize"}));
        assert_eq!(init[0]["result"]["capabilities"]["textDocumentSync"], 1);
        assert!(
            server
                .handle(json!({"jsonrpc": "2.0", "id": 1, "result": null}))
                .is_empty()
        );
        assert_eq!(
            server.handle(json!({"jsonrpc": "2.0", "id": 9, "method": "initialized"}))[0]["error"]
                ["code"],
            -32600
        );
        assert_eq!(
            server.handle(
                json!({"jsonrpc": "2.0", "id": 9, "method": "textDocument/didOpen", "params": {}})
            )[0]["error"]["code"],
            -32600
        );
        let bad = server.handle(json!({"jsonrpc": "2.0", "method": "textDocument/didOpen",
            "params": {"textDocument": {"uri": "memory:main", "version": 1, "text": "x ="}}}));
        assert_eq!(bad[0]["params"]["version"], 1);
        assert_eq!(bad[0]["params"]["diagnostics"].as_array().unwrap().len(), 1);
        let stale = server.handle(json!({"jsonrpc": "2.0", "method": "textDocument/didChange",
            "params": {"textDocument": {"uri": "memory:main", "version": 1},
                       "contentChanges": [{"text": "x = 1; x"}]}}));
        assert!(stale.is_empty());
        let null_range =
            server.handle(json!({"jsonrpc": "2.0", "method": "textDocument/didChange",
            "params": {"textDocument": {"uri": "memory:main", "version": 2},
                       "contentChanges": [{"range": null, "text": "x = 1; x"}]}}));
        assert!(
            null_range[0]["params"]["diagnostics"]
                .as_array()
                .unwrap()
                .is_empty()
        );
        let fixed = server.handle(json!({"jsonrpc": "2.0", "method": "textDocument/didChange",
            "params": {"textDocument": {"uri": "memory:main", "version": 3},
                       "contentChanges": [{"text": "x = 1; x"}]}}));
        assert_eq!(fixed[0]["params"]["version"], 3);
        assert!(
            fixed[0]["params"]["diagnostics"]
                .as_array()
                .unwrap()
                .is_empty()
        );
        let missing = server.handle(json!({"jsonrpc": "2.0", "method": "textDocument/didChange",
            "params": {"textDocument": {"uri": "memory:main", "version": 4},
                       "contentChanges": [{"text": ".unknown"}]}}));
        assert_eq!(missing[0]["params"]["diagnostics"][0]["severity"], 3);
        let closed = server.handle(json!({"jsonrpc": "2.0", "method": "textDocument/didClose",
            "params": {"textDocument": {"uri": "memory:main"}}}));
        assert!(
            closed[0]["params"]["diagnostics"]
                .as_array()
                .unwrap()
                .is_empty()
        );
        assert_eq!(
            server.handle(json!({"jsonrpc": "2.0", "id": "unknown", "method": "test"}))[0]["error"]
                ["code"],
            -32601
        );
        assert_eq!(
            server.handle(json!({"jsonrpc": "2.0", "id": 4, "method": "shutdown"}))[0]["result"],
            Value::Null
        );
        server.handle(json!({"jsonrpc": "2.0", "method": "exit"}));
        assert_eq!(server.exit_code(), Some(0));
        let mut other = Server::default();
        other.handle(json!({"jsonrpc": "2.0", "method": "exit"}));
        assert_eq!(other.exit_code(), Some(1));
    }

    #[test]
    fn idless_initialize_and_shutdown_do_not_reply_or_change_state() {
        let mut server = Server::default();
        assert!(
            server
                .handle(json!({"jsonrpc": "2.0", "method": "initialize"}))
                .is_empty()
        );
        let before = server.handle(json!({"jsonrpc": "2.0", "id": 1, "method": "test"}));
        assert_eq!(before[0]["error"]["code"], -32002);

        assert_eq!(
            server.handle(json!({"jsonrpc": "2.0", "id": 2, "method": "initialize"}))[0]["id"],
            2
        );
        assert!(
            server
                .handle(json!({"jsonrpc": "2.0", "method": "shutdown"}))
                .is_empty()
        );
        let still_running = server.handle(json!({"jsonrpc": "2.0", "id": 3, "method": "test"}));
        assert_eq!(still_running[0]["error"]["code"], -32601);
        assert!(
            server.handle(json!({"jsonrpc": "2.0", "id": 4, "method": "shutdown"}))[0]["result"]
                .is_null()
        );
    }
}
