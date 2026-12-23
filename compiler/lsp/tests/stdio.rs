// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use serde_json::{Value, json};
use sigmal_lsp::{read_frame, write_frame};
use std::io::{Cursor, Write};
use std::process::{Command, Stdio};

#[test]
fn stdio_transcript_returns_only_framed_protocol_messages() {
    let mut input = Vec::new();
    for message in [
        json!({"jsonrpc": "2.0", "id": "start", "method": "initialize"}),
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
            "textDocument": {"uri": "memory:main", "version": 1, "languageId": "sigmal", "text": "x ="}}}),
        json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
            "textDocument": {"uri": "memory:main", "version": 2},
            "contentChanges": [{"text": "x = 1; x"}]}}),
        json!({"jsonrpc": "2.0", "id": "colors", "method": "textDocument/semanticTokens/full",
            "params": {"textDocument": {"uri": "memory:main"}}}),
        json!({"jsonrpc": "2.0", "method": "textDocument/didClose", "params": {
            "textDocument": {"uri": "memory:main"}}}),
        json!({"jsonrpc": "2.0", "id": 9, "method": "shutdown"}),
        json!({"jsonrpc": "2.0", "method": "exit"}),
    ] {
        write_frame(&mut input, &message).unwrap();
    }
    let mut child = Command::new(env!("CARGO_BIN_EXE_sigmal-lsp"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(&input).unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let mut reader = Cursor::new(output.stdout);
    let mut messages = Vec::new();
    while let Some(frame) = read_frame(&mut reader).unwrap() {
        messages.push(serde_json::from_slice::<Value>(&frame).unwrap());
    }
    assert_eq!(messages.len(), 6);
    assert_eq!(messages[0]["id"], "start");
    assert_eq!(
        messages[1]["params"]["diagnostics"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    assert!(
        messages[2]["params"]["diagnostics"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    assert!(
        messages[4]["params"]["diagnostics"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    assert_eq!(messages[3]["id"], "colors");
    assert_eq!(
        messages[3]["result"]["data"],
        json!([0, 0, 1, 0, 0, 0, 2, 1, 4, 0, 0, 2, 1, 1, 0, 0, 3, 1, 0, 0])
    );
    assert_eq!(messages[5]["id"], 9);
}
