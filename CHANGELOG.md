# Changelog

## 0.3.1

This release came out of attacking the tool with hostile problems and submissions. None of them got a wrong proof accepted. Bounties and reviews from 0.3.0 stay valid.

- A problem file could replace its report with a link to a JSON file outside the sandbox, and `vet` would read and print it. It could also use a named pipe and make `vet` wait forever, whatever `--timeout` said. Both are refused now.
- Names, statements and reviews are printed without terminal codes, and a line break in one cannot look like a new line of the report. Before, a theorem's name could wipe the findings off the screen.
- New warning `hidden-characters`, for invisible characters in the source.
- Error messages from a submission are cut to a readable length. One could print 60 MB.
- A submission that runs out of time no longer leaves a temporary file behind.

## 0.3.0

Bounties and reviews from 0.2.0 stay valid, with one exception: `check` refuses a statement whose file can run code of its own, unless `runs-code` was accepted when it was locked.

### Forged reports

- New warning `runs-code`. A Lean file can run code while it compiles, and in 0.2.0 that code could replace the whole report with one that has no findings. Now a separate pass reads the file first, without running any of it, and reports everything in it that could run code. That finding cannot be removed by the file.
- Scanning, compiling and reporting each get their own folder, so code in the file cannot leave anything behind for the next step.

### Reviews and payouts

- `review --sign KEY` signs a review with an SSH key. With `--signers FILE`, `status` and `check` only count approvals signed by the people listed there.
- `check --terms HASH` refuses a bounty whose terms are not the ones you published.
- `status --json`, and `status` shows accepted findings with the reasons given for them.

### Fixes

- Two threads that vet for the first time at the same moment no longer break each other.
- Files that use Lean's `module` keyword are tested, from vetting to judging.
- CI covers Mathlib, and checks the latest stable Lean every week.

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
