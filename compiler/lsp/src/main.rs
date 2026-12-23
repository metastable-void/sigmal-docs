// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use serde_json::{Value, json};
use sigmal_lsp::{Server, read_frame, write_frame};
use std::io::{self, BufReader, BufWriter};

fn main() -> io::Result<()> {
    let mut input = BufReader::new(io::stdin().lock());
    let mut output = BufWriter::new(io::stdout().lock());
    let mut server = Server::default();
    while let Some(frame) = read_frame(&mut input)? {
        let messages = match serde_json::from_slice::<Value>(&frame) {
            Ok(message) => server.handle(message),
            Err(_) => vec![json!({"jsonrpc": "2.0", "id": null,
                                  "error": {"code": -32700, "message": "Parse error"}})],
        };
        for message in messages {
            write_frame(&mut output, &message)?;
        }
        if let Some(code) = server.exit_code() {
            std::process::exit(code);
        }
    }
    std::process::exit(1)
}
