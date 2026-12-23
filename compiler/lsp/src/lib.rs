// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! In-memory LSP state. The transport and any editor-specific setup live outside it.
use serde_json::{Value, json};
use sigmal::{Compiler, Diagnostic, ErrorKind};
use std::collections::BTreeMap;
use std::io::{self, BufRead, Read, Write};

const MAX_HEADER: u64 = 8192;
const MAX_MESSAGE: usize = 16 * 1024 * 1024;

struct Document {
    text: String,
    version: i64,
}

#[derive(Default)]
pub struct Server {
    initialized: bool,
    shutdown: bool,
    exit_code: Option<i32>,
    documents: BTreeMap<String, Document>,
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
                    return vec![error(Value::Null, -32600, "Initialize requires an id")];
                };
                self.initialized = true;
                return vec![json!({
                    "jsonrpc": "2.0", "id": id,
                    "result": {"capabilities": {"textDocumentSync": 1},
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
                    return vec![error(Value::Null, -32600, "Shutdown requires an id")];
                };
                self.shutdown = true;
                vec![json!({"jsonrpc": "2.0", "id": id, "result": null})]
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
                vec![self.diagnostics(uri)]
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
                vec![self.diagnostics(uri)]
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
                vec![
                    json!({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics",
                            "params": {"uri": uri, "diagnostics": []}}),
                ]
            }
            "initialized" | "textDocument/didSave" | "$/cancelRequest" => Vec::new(),
            _ => id
                .map(|id| vec![error(id, -32601, "Method not found")])
                .unwrap_or_default(),
        }
    }

    fn diagnostics(&self, uri: &str) -> Value {
        let document = &self.documents[uri];
        // shortcut: checks run on the protocol thread; add cancellation when they block editing.
        let diagnostics: Vec<Value> = Compiler::new()
            .check(document.text.as_bytes())
            .err()
            .into_iter()
            .map(|diagnostic| lsp_diagnostic(&document.text, diagnostic))
            .collect();
        json!({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics",
               "params": {"uri": uri, "version": document.version, "diagnostics": diagnostics}})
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
}
