# Contributing to Sigmal

The language specification lives in `book/src/`. When a rule changes, update its examples and the chapters that rely on it. Add new chapters to [the table of contents](book/src/SUMMARY.md). From the repository root, run `mdbook build book` to check the book or `mdbook serve book` to preview it.

Keep Sigmal small, focused, and expressive enough for both systems code and proofs. Start a design proposal with a program or proof someone needs to write. Prefer a library definition or an expansion into existing core terms when it expresses that example clearly. If the example needs a new language rule, explain what the rule makes possible. [Design rationale](book/src/design/index.md#design-rationale)

## Checking the proofs

Run the Agda fixtures when you change a proof or a rule they model. The book gives the tested Agda version, the command that checks every fixture, and an example of a change the checker rejects. [Replaying the proof fixtures](book/src/design/implementation-gaps.md#replaying-the-proof-fixtures)

## Committing and syncing

Use `./commit.sh` to create a signed, signed-off commit. List the paths that belong to your change. To commit what you have already staged, omit the paths. Use `./sync.sh` to fetch from the remote, rebase the current branch onto its upstream, and push.

```sh
./commit.sh -m "Clarify record field scope" book/src/design/core/syntax.md
./sync.sh
```

## Coding agents

Keep the design and the work simple. When several approaches satisfy the same rule, choose the one that gets the specification finished sooner and is easiest to check for correctness.

Both the main agent and its subagents should use scripts to route routine work and automate mechanical tasks. For example, a script can select the checks for each changed file or update a repeated link across chapters. Review the resulting diff and verify the changes before committing.

Prefer a smaller model for delegated work. In Codex, use `gpt-6.2-terra` when available, or a comparable lightweight model. Choose a more capable model when a difficult task needs it. Give each subagent a bounded scope and a concrete result to check.

Consult Claude Code before settling any important or difficult decision. Give it the assumptions and ask where the proposal could fail. If Claude Code is your main agent, also ask a coding agent from another provider for an independent review. Check the conclusions against the specification, a primary source, or a test.

When writing English, use any available natural-language writing skills to make the prose read naturally and explain the technical details clearly.
