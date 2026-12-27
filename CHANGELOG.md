# Changelog

## 0.2.0

Reviews recorded by 0.1.0 do not count any more, because they do not say which terms they approved. Review those bounties again. Fingerprints are unchanged, except for statements that contain a `by` proof.

### Payouts

- `sorryAx` can no longer be a permitted axiom. Before, adding it to a reviewed bounty made `check` accept `sorry`.
- Reviews approve the allowed axioms, Lean version, findings and accepted warnings as well as the statement.
- `check` vets the statement again instead of trusting the findings in the file, and uses the version of Lean the bounty was locked with.
- An unexpected crash exits with 2. It used to exit with 1, which means "rejected".

### Bounties that nobody could win

- New blocker `unportable-name` for `private` definitions and unnamed instances. The judge rejects every submission for these.
- `lock` refuses statements that import the project's own files, and dependencies that are local paths.
- `lock` and `check` need Lean 4.37. The documentation said 4.35, but the judge in 4.35 and 4.36 has no JSON report, so `check` could not accept any proof there.

### Vetting

- The tool works after `pip install`, from any directory. Before, it only ran from its own source folder.
- Lean itself now finds the theorem to vet, so attributes, namespaces, nested comments and quoted names work. `@[simp] theorem` used to be skipped, and another theorem vetted in its place.
- Code in a vetted file can no longer read home directories or environment variables, and there is a warning when there is no sandbox.
- For a statement that ends in `False`, `no-witness` no longer asks for a counterexample to the statement.
- Renaming a theorem no longer changes its fingerprint when the statement contains a `by` proof.
- Works with Lean 4.38.0-rc2, which has a new kind of literal and a different judge report.

### Files

- Bounty files are checked against the schema when they are read, and replaced in one step when they are written.
- `lock` does not overwrite a bounty file unless you pass `--force`.
- Negative or non-finite rewards, and negative review counts, are refused.

## 0.1.0

Initial release.
