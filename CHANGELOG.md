# Changelog

## 0.5.0

Bounties and reviews from 0.4.0 stay valid, and fingerprints are unchanged. `check` may now refuse an older bounty, if `vet` has since learned that its statement is false.

### Many statements at once

- New command `batch` vets every theorem whose proof is `sorry` in many files and folders, points out statements that mean the same, and writes a summary for people, programs or GitHub.
- A GitHub Action (`action.yml`) vets the Lean files in a pull request, shows the findings next to the code and comments on the pull request.
- A workflow publishes releases to PyPI, once PyPI has been told to trust it.

### Vetting

To measure this, 34 new statements were written after the engine was finished and tried once on both versions. Of the 22 broken ones, `vet` gave the right findings for 18, and 0.4.0 for 15. Of the 12 good ones, both handled 11 without a false alarm. The causes of the misses have been fixed since, and all 34 are in `tests/corpus`, together with the ones that 0.4.0 missed.

- `vacuous` finds contradictions that take induction, such as a sequence of natural numbers that always goes down, or one that always goes up and stays below a bound.
- `false` covers more claims about swapped quantifiers, trees, primes and squares.
- You can state examples of what your definitions should accept and refuse, in theorems called `<name>.example1` and so on. `vet` settles them, with the new findings `wrong-example`, `unproved-example` and `no-example`.
- Division that comes out even, as in `if n % 2 = 0 then n / 2 else ...`, no longer gets a warning.
- Tactics run side by side, and a file is scanned while it compiles.

### Meaning

- `lock --informal` stores the problem in ordinary words in the bounty file. `status` shows it next to the Lean and the examples.
- New command `opinion` asks a language model what the Lean says, and whether that is the problem in words. It is optional, needs an extra package and an API account, and never counts as a review.

### Security

- `check` no longer lets a bounty file choose how hard the second vetting looks. A file with a tiny `budget` could hide that its statement is false.
- `check` refuses a file that shows reviewers another statement, or other definitions, than the ones in its Lean source.

### Submissions

- `seal`, `submit`, `reveal` and `submissions` settle who was first, without a solver having to show a proof before their claim to it is on record. The log of submissions shows if it was changed.
- `lock --deadline` and `--reveal-days` set the time for that.
- `check --sign` signs a verdict, and `verify` checks one.

### A site for bounties

- `site` checks a folder of bounties and makes web pages from it. `docs/platform.md` shows how to run a platform from a Git repository with that. It links to a payment page if there is one, and never handles money.
- `lock --payment` stores that link.

### Limits

- `--memory` stops Lean when it and everything it started use more than that many GB, by default 80% of the machine. This needs Linux.
- When time runs out, everything that Lean started is stopped too.

## 0.4.0

This release came out of testing every part of the tool against a large set of statements, damaged files and submissions. Bounties and reviews from 0.3.1 stay valid, and fingerprints are unchanged. `check` may now refuse an older bounty, if `vet` has since learned that its statement is false.

### Vetting

To measure this, 34 statements were written after the engine was finished and tried once on both versions. Of the 24 broken ones, `vet` now gives the right findings for 21, up from 6. Of the 10 good ones, it now handles 9 without a false alarm, up from 5. It still misses some false claims about swapped quantifiers and about trees. About 170 statements are in `tests/corpus` now, where CI checks them.

- The search for counterexamples and for examples that satisfy the hypotheses knows many more kinds of values: functions, relations, propositions, lists, pairs, rational numbers, sets, permutations, types, and values built with the constructors of the file's own types. It starts with a few values for every variable and widens from there, so it no longer gets stuck on the first ones.
- It also uses hypotheses that cannot simply be computed, by proving them with a few quick tactics.
- `vacuous` finds hypotheses about types without elements, and contradictions between small cases of a hypothesis about all numbers.
- New warning `wrapping-arithmetic` for `Fin`, `BitVec`, `UInt8` and the like.
- `division-by-zero` covers `x % 0`, `nat-subtraction` covers `Nat.pred` and `Nat.sub`, and `junk-value` covers `xs[i]!`, `Int.toNat`, real powers and about twenty more library functions.
- No more warnings about cases that the hypotheses rule out, about `/` and `⁻¹` in a group, or about `∃ x, P → Q x` where P does not mention x.

### Bounty files

- Reviews made at the same moment are all kept. In a test with 20 at once, 7 were lost, and a lost review can be a rejection.
- One name typed two ways, with an invisible character or a differently encoded accent, no longer counts as two people.
- With `--signers`, at least one signed approval is always needed. Before, a file edited to need 0 reviews passed.
- A file in which a key appears twice is refused, because programs disagree on which one counts.
- Files that are too deep or contain huge numbers or broken Unicode get a clear error instead of a crash report.
- Problem and solution files that start with a byte order mark, as some Windows editors write them, are read normally.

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
