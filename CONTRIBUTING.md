# Contributing to Sigmal

The language specification lives in `book/src/`. When a rule changes, update its examples and the chapters that rely on it. Add new chapters to [the table of contents](book/src/SUMMARY.md). From the repository root, run `mdbook build book` to check the book or `mdbook serve book` to preview it.

## Checking the proofs

The book includes Agda models for parts of the specification. To check them all with Agda 2.8.0, copy the `.agda` files from `book/src/examples/` into an empty directory, change to that directory, and run the loop below. Some fixtures import each other. Keeping them together lets Agda resolve the imports and keeps generated interface files outside the book.

```sh
(
    for proof in *.agda; do
        agda --no-libraries -Werror "$proof" || exit 1
    done
)
```

## Committing and syncing

Use `./commit.sh` to create a signed, signed-off commit. List the paths that belong to your change. To commit what you have already staged, omit the paths. Use `./sync.sh` to fetch from the remote, rebase the current branch onto its upstream, and push.

```sh
./commit.sh -m "Clarify record field scope" book/src/design/core/syntax.md
./sync.sh
```

## Coding agents

Delegate simple bulk tasks, such as updating a repeated link across chapters, to subagents running a smaller model. In Codex, use `gpt-6.2-terra` when available, or a comparable lightweight model. Give each subagent a bounded set of files and a concrete result to check. Review the combined diff and verify the changes before committing.

For difficult tasks, question your own reasoning and ask a coding agent from another provider for an independent review. Give it the assumptions and ask where the proposed solution could fail. Check both your conclusion and the reviewer’s against the specification, a primary source, or a test.
**Do this often**.

When writing English, use any available natural-language writing skills to make the prose read naturally and explain the technical details clearly.
