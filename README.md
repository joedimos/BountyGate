# bountygate

Vet a Lean statement **before** anyone is paid to prove it.

Lean can confirm that a proof is correct. It cannot tell you that the statement was worth proving. If a bounty's hypotheses contradict each other, or a typo makes it trivial, someone will collect the reward without solving the problem. `bountygate` catches the mechanical cases, makes people sign off on the rest, and freezes the result in a file that a proof can be judged against.

```
$ bountygate vet fermat.lean
fermat_like : ∀ (a b c n : Nat), n > 2 → n < 3 → a > 0 → a ^ n + b ^ n ≠ c ^ n

  ✗ vacuous: the hypotheses contradict each other, so the statement holds for no interesting reason
      `omega` derives False from the hypotheses alone

BLOCKED: 1 problem to fix
```

## Install

You need Python 3.9+ and [Lean](https://lean-lang.org/install/). `vet` works with Lean 4.35 or later. `lock` and `check` need 4.37 or later, because older versions have no judge that the tool can read. `check` also needs Linux, `bubblewrap` and an ordinary (non-root) user.

```
pip install .
```

## From statement to payout

```
# 1. Look for problems
bountygate vet problem.lean

# 2. Freeze it. This fails while a problem is open or a warning has no answer
bountygate lock problem.lean -o bounty.json --title "Products of sums of two squares" --reward 50

# 3. Two people say, in their own words, what the Lean means
bountygate review bounty.json --by Ada --approve --reads-as "If m and n are sums of two squares, so is mn"

# 4. Store the `terms` hash that this prints, and publish
bountygate status bounty.json

# 5. Judge a submission against exactly what you published
bountygate check bounty.json solution.lean --terms sha256:...
```

`vet` and `lock` pick the theorem whose proof is `sorry`. If there are several, name one: `bountygate vet problem.lean Namespace.name`.

For a statement that imports Mathlib, add `--project path/to/project`, where the project is already built. The bounty file records the exact version of every dependency. A bounty can import the project's dependencies, but not the project's own files, because a solver would not have them.

`vet`, `batch`, `status` and `check` take `--json`, for use from other programs.

Exit codes: 0 for clean, ready or accepted; 1 for blocked, not ready or rejected; 2 for an error, which is never a verdict on a proof.

## Many statements at once

`batch` vets every theorem whose proof is `sorry`, in as many files and folders as you like:

```
$ bountygate batch problems/
✓ problems/squares.lean:4  sum_two_squares_mul  clean
✗ problems/fermat.lean:1  fermat_like  vacuous

2 statements in 2 files: 1 clean, 1 blocked
```

`--json FILE` saves the full reports and `--markdown FILE` a summary. The exit code is 1 if a statement is blocked (`--fail-on warning` or `never` changes that), and 2 if one could not be vetted. Two entries with the same meaning are pointed out, even if they are written differently.

### On GitHub

This workflow vets the Lean files that a pull request adds or changes, shows each finding next to its line, and posts a summary as a comment:

```yaml
name: statements
on: pull_request
permissions:
  contents: read
  pull-requests: write  # for the comment
jobs:
  vet:
    runs-on: ubuntu-24.04
    steps:
      - uses: actions/checkout@v6
      - uses: joedimos/BountyGate@main
        with:
          paths: problems
```

A pull request from a fork gets a token that cannot comment. The findings are then in the job's summary. **Do not switch to `pull_request_target` to get around that**, because it would run a stranger's Lean code in a job that can write to your repository. For statements that import Mathlib, build your project in an earlier step and pass `project: path/to/project`. All the inputs are in [`action.yml`](action.yml).

## What `vet` looks for

**Blockers.** The first three rows are only reported with a proof that Lean's kernel has accepted, so they are not guesses.

| Code | Meaning |
| --- | --- |
| `vacuous` | the hypotheses contradict each other |
| `false` | the statement is false, usually with a counterexample |
| `trivial`, `known` | automation proves it, or the library already has it |
| `axiom-in-statement`, `extra-axiom` | the file assumes something it should not |
| `unfinished-definition`, `unfinished-statement` | `sorry` is hiding in the statement |
| `bad-witness` | the supplied example does not satisfy the hypotheses |
| `wrong-example` | an example of yours is false, so a definition does not say what you meant |
| `unportable-name` | a `private` definition or an unnamed instance, which no submission can reproduce, so nobody could be paid |

Only `trivial` and `known` can be accepted, with `--accept trivial="a warm-up for students"`.

**Warnings.** Fix them, or accept each one with a reason that is stored in the bounty file.

| Code | Meaning |
| --- | --- |
| `runs-code` | the file contains `#eval`, a macro, an `initialize` or anything else that can run code, and code can forge a report |
| `hidden-characters` | invisible characters, such as ones that reverse text, can show a reviewer something other than what Lean reads |
| `no-witness` | nobody has shown that the hypotheses can hold together |
| `unused-variable`, `ignored-argument` | often a typo or a missing hypothesis |
| `placeholder-definition`, `opaque-definition` | a definition that says nothing |
| `overridden-instance`, `custom-notation` | `+` or `<` may not mean what they normally do |
| `nat-subtraction`, `integer-division`, `division-by-zero`, `junk-value` | Lean's convention differs from the usual one, as in 2 - 5 = 0 on ℕ. There is no warning where the hypotheses rule the odd case out, as `b > 0` does for `a / b` |
| `wrapping-arithmetic` | types such as `Fin n` and `UInt8` start again from 0, so 200 + 100 = 44 |
| `exists-implies` | `∃ x, P x → Q x` where `∧` was probably meant |
| `unproved-example` | nobody has shown that an example of yours holds |
| `already-proved` | the file already contains a proof |

Two notes need no answer: `undocumented-definition` lists definitions without a docstring, and `no-example` lists definitions that no example mentions. Reviewers will have to work those out for themselves.

To look for counterexamples, `vet` tries small values for every variable: numbers, lists, functions, relations, propositions, and whatever the constructors of your own types give. `--budget` sets how long it may search.

To answer `no-witness`, add a theorem called `<name>.witness`. The report prints the exact statement to use.

### Examples

A definition can be wrong in a way that no tool can see, because it does not know what you meant. So say what you know about it, in theorems whose names start with `<name>.example`:

```lean
def IsPrime (n : Nat) : Prop := ∀ m, m ∣ n → m = 1 ∨ m = n

theorem goldbach (n : Nat) (h : n > 2) (even : n % 2 = 0) : ∃ p q, IsPrime p ∧ IsPrime q ∧ n = p + q := by sorry

theorem goldbach.example1 : IsPrime 7 := by sorry
theorem goldbach.example2 : ¬ IsPrime 9 := by sorry
theorem goldbach.example3 : ¬ IsPrime 1 := by sorry
```

`vet` settles them by itself if it can. Here it reports `wrong-example` for the last one, because this definition calls 1 a prime. If it cannot tell, replace the `sorry` with a proof. The examples become part of the bounty file.

## Checking the meaning

`vet` can say that a statement is false, but not that it is another statement than the one you had in mind. Three things help with that: the examples above, the problem in ordinary words, and a second opinion.

Store the problem in ordinary words when you lock it, so that reviewers can compare. The words become part of what they approve:

```
bountygate lock problem.lean --informal "The product of two sums of two squares is a sum of two squares"
bountygate lock problem.lean --informal @problem.txt
```

`opinion` asks a language model. The model first gets only the Lean, without comments and without the name of the theorem, and says what it states. Only then does it see the problem in words, and looks for differences:

```
pip install '.[opinion]'
ant auth login   # or set ANTHROPIC_API_KEY, ant CLI: https://platform.claude.com/docs/en/cli-sdks-libraries/cli/quickstart
bountygate opinion bounty.json --model MODEL
bountygate opinion problem.lean --informal @problem.txt --model MODEL
```

This sends the statement to Anthropic's API, which costs a little money each time, and nothing else in this tool does. Without `--model`, it lists the models that you can choose from. The exit code is 1 if the model sees a difference or cannot tell. **An opinion never counts as a review.** A model can be wrong both ways, and the text of a problem can be written to mislead it.

## The bounty file

`bounty.json` is self-contained: source, the problem in words, examples, Lean and dependency versions, findings, accepted warnings, reviews and allowed axioms. The format is described in [`bounty.schema.json`](bountygate/bounty.schema.json).

Its `fingerprint` is a hash of what the statement means to Lean, including the definitions it relies on. Reformatting, or renaming the theorem or a bound variable, leaves it unchanged. Changing a definition or renaming a universe variable does not. That makes it usable for spotting duplicate bounties and for linking reuse of the same statement across projects.

A review approves the `terms`: a hash of everything in the file except the title, the reward and the reviews. If the allowed axioms, the Lean version, a finding or the source changes, earlier approvals stop counting. A rejection stands until the same person approves.

Someone who can edit the file can also edit its reviews. **When you publish a bounty, store its `terms` hash somewhere else**, and pass it to `check --terms`, which refuses a file with any other terms.

### Signed reviews

`--by` is only a name. To make sure that a review comes from the person it names, have reviewers sign with the SSH keys they already have:

```
bountygate review bounty.json --by ada@example.com --approve --reads-as "..." --sign ~/.ssh/id_ed25519
```

List the reviewers you trust in a file, in the format that [`ssh-keygen` calls `allowed_signers`](https://man.openbsd.org/ssh-keygen#ALLOWED_SIGNERS), with one name and public key per line:

```
ada@example.com ssh-ed25519 AAAAC3Nza...
```

Then pass `--signers FILE` to `status` and `check`, and approvals without a valid signature do not count. At least one signed approval is needed then, even for a bounty that was locked with `--reviews 0`. Rejections count either way. Signing needs OpenSSH 8.2 or later.

## How proofs are judged

`check` first vets the locked statement again, with the version of Lean it was locked with, and refuses to go on if the statement no longer passes, or if the file shows reviewers something other than what Lean reports. It does not trust the findings in the file.

It does not implement its own judge. It rebuilds the locked statement and hands both files to `lake comparator`, the judge that ships with Lean. That confirms the submission proves the same statement, uses only allowed axioms and passes the kernel, inside a sandbox. Tell solvers to copy the line with the theorem as it is: they may rename its bound variables, but the judge refuses a proof that renames a universe variable, even a correct one. `--paranoid` adds the independent kernels bundled with Lean.

### Signed verdicts

`check --verdict FILE` saves the verdict, and `--sign KEY` signs it with an SSH key. Whoever pays can then confirm who judged which proof for which bounty, without running Lean:

```
bountygate check bounty.json solution.lean --verdict verdict.json --sign ~/.ssh/id_ed25519
bountygate verify verdict.json --signers judges.txt --terms sha256:... --solution solution.lean
```

`verify` exits with 0 for an accepted proof, 1 for a rejected one, and 2 if nobody in `judges.txt` signed exactly this verdict. A check that skips something, as with `--trust-lock`, cannot be signed.

`lock --axiom NAME` replaces the three standard axioms with your own list. `sorryAx` is always refused, and any other addition is shown by `status` and `check`.

## Who was first

Whoever sends in a proof shows it to somebody, who could claim it as their own. To prevent that, a solver first hands in a *seal*, which proves that they have the proof without showing it. They show the proof later, and the earliest seal with a correct proof wins.

```
# The solver checks the proof, seals it, and sends the seal
bountygate check bounty.json solution.lean
bountygate seal bounty.json solution.lean --by "Emmy"

# The host writes it into the log, and returns the receipt that this prints
bountygate submit bounty.json sha256:... --by "Emmy"

# The solver sends solution.lean and solution.lean.seal.json. The host opens the seal and judges the proof
bountygate reveal bounty.json solution.lean solution.lean.seal.json --verdict verdict.json --sign ~/.ssh/id_ed25519

# Anybody who has the log can see where things stand
bountygate submissions bounty.json --receipt sha256:...
```

- A proof has to be shown within 14 days of its seal. `lock --reveal-days` changes that, and `lock --deadline 2030-12-31` sets when the last seal is taken. Both are part of the terms.
- A winner is final once every earlier seal has been opened or can no longer be. So a stranger who hands in empty seals can delay a payout by that many days, but not prevent it.
- Every line of the log contains the hash of the line before it. A host who rewrites the log can still make a consistent new one, but a solver's receipt will not be in it. Publish the log, or its `head`, after every change. The times are the host's word.
- A seal is tied to the solver's name, the terms and the exact text of the solution.

## A site for bounties

A folder of bounty files is enough to run a public list of them. `site` checks the folder and turns it into web pages, with a page for each bounty: the problem in words and in Lean, the examples, the reviews, the submissions, and how to take part.

```
bountygate site bounties/ -o public/ --title "Lean bounties"
```

It refuses files that were edited after locking, logs that do not add up, two open bounties for the same statement, and an open bounty for a statement that is solved already. [`docs/platform.md`](docs/platform.md) shows how to run this from a Git repository, where people propose bounties in pull requests and GitHub checks and publishes them. It also says what such a site leaves to you, above all the money.

## Limits

- **A clean report is not proof that the statement is right.** Automation misses subtle contradictions and false claims, and it cannot know what you intended. That is what the reviews are for.
- **Lean files can run code while they compile, and that code can forge a report.** So `vet` first reads the file without running it and reports `runs-code` if it finds anything that could. Do not accept that warning for a file from someone you do not trust. The check errs on the side of reporting, but it is new, and nobody else has tried to break it yet. If strangers can post bounties, also run `vet` on your own server in a throwaway container.
- **The sandbox needs `bubblewrap`.** With it, code in a file has no network, cannot see home directories, gets no environment variables beyond `PATH` and the locale, and can only write to a temporary folder. Without it, `vet` prints a warning and the code runs with your permissions.
- **Limits on time and memory.** `--timeout` bounds the time. On Linux, `--memory` bounds the memory that Lean and everything it starts may use together, by default 80% of the machine. A file that exceeds either exits with 2, which is no verdict. Memory is measured five times a second, so a program can go over for a moment. Disk use is not limited, except in the sandbox's own `/tmp`.
- **It does not handle money.** The reward is a label, and `lock --payment URL` only stores a link.

## Tests

```
python3 -m unittest discover tests
```

Five files need no Lean, apart from two tests that are skipped without it: `test_bounty.py` covers the rules about the bounty file, `test_batch.py` vetting many files, `test_opinion.py` second opinions (against a stand-in for the API), `test_submissions.py` seals, the log and signed verdicts, and `test_site.py` the site. `tests/test_corpus.py` vets the statements in `tests/corpus`, well over a hundred good and bad ones, and compares the findings. If `vet` gets one of yours wrong, add it there. Run the rest as an ordinary user, because the judge is not meant to run as root and its tests are skipped there. On Ubuntu 24.04 and later, `bubblewrap` may need `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`. Set `BOUNTYGATE_MATHLIB` to a built project that depends on Mathlib to include the Mathlib tests.

CI runs them on Lean 4.35.0, 4.37.0, 4.37.1 with Mathlib 4.37.1, and the latest stable release, which it also checks every week. The Mathlib tests use its core tactic modules, not the whole library, so expect `vet` to be slower with `import Mathlib`.

Licensed under Apache 2.0.
