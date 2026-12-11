# Contributing to Sigmal

The language specification lives in `book/src/`. When a rule changes, update its examples and the chapters that rely on it. Add new chapters to [the table of contents](book/src/SUMMARY.md). From the repository root, run `mdbook build book` to check the book or `mdbook serve book` to preview it.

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

Delegate simple bulk tasks, such as updating a repeated link across chapters, to subagents running a smaller model. In Codex, use `gpt-6.2-terra` when available, or a comparable lightweight model. Give each subagent a bounded set of files and a concrete result to check. Review the combined diff and verify the changes before committing.

For difficult tasks, question your own reasoning and ask a coding agent from another provider for an independent review. Give it the assumptions and ask where the proposed solution could fail. Check both your conclusion and the reviewer’s against the specification, a primary source, or a test.
**Do this often**.

When writing English, use any available natural-language writing skills to make the prose read naturally and explain the technical details clearly.
