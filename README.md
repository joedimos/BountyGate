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

You need Python 3.9+ and [Lean](https://lean-lang.org/install/). Judging proofs also needs Lean 4.35 or later, Linux and `bubblewrap`.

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

# 4. Judge a submission
bountygate check bounty.json solution.lean
```

For a statement that imports Mathlib, add `--project path/to/project`, where the project is already built. The bounty file records the exact version of every dependency.

Exit codes: 0 for clean, ready or accepted; 1 for blocked, not ready or rejected; 2 for an error.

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

Only `trivial` and `known` can be accepted, with `--accept trivial="a warm-up for students"`.

**Warnings.** Fix them, or accept each one with a reason that is stored in the bounty file.

| Code | Meaning |
| --- | --- |
| `no-witness` | nobody has shown that the hypotheses can hold together |
| `unused-variable`, `ignored-argument` | often a typo or a missing hypothesis |
| `placeholder-definition`, `opaque-definition` | a definition that says nothing |
| `overridden-instance`, `custom-notation` | `+` or `<` may not mean what they normally do |
| `nat-subtraction`, `integer-division`, `division-by-zero`, `junk-value` | Lean's convention differs from the usual one, as in 2 - 5 = 0 on ℕ |
| `exists-implies` | `∃ x, P x → Q x` where `∧` was probably meant |
| `already-proved` | the file already contains a proof |

To answer `no-witness`, add a theorem called `<name>.witness`. The report prints the exact statement to use.

## The bounty file

`bounty.json` is self-contained: source, Lean and dependency versions, findings, accepted warnings, reviews and allowed axioms. The format is described in [`bounty.schema.json`](bountygate/bounty.schema.json).

Its `fingerprint` is a hash of what the statement means to Lean, including the definitions it relies on. Reformatting, or renaming the theorem or a bound variable, leaves it unchanged. Changing a definition does not. That makes it usable for spotting duplicate bounties and for linking reuse of the same statement across projects.

## How proofs are judged

`check` does not implement its own judge. It rebuilds the locked statement and hands both files to `lake comparator`, the judge that ships with Lean. That confirms the submission proves the same statement, uses only allowed axioms and passes the kernel, inside a sandbox. `--paranoid` adds the independent kernels bundled with Lean.

## Limits

- **A clean report is not proof that the statement is right.** Automation misses subtle contradictions, and it cannot know what you intended. That is what the reviews are for.
- **`vet` guards against mistakes, not hostile authors.** Lean files can run code while they compile. The tool blocks network access and outside writes when `bubblewrap` is installed, but a determined author could still forge a report. If strangers can post bounties, run `vet` on your own server in a throwaway container.
- **Reviews are not signed.** `--by` is only a name. A platform should fill it in from a logged-in account.
- **It does not handle money.** The reward is a label.
- **Files that use Lean's `module` keyword have not been tested.**

## Tests

```
python3 -m unittest discover tests
```

Run them as an ordinary user, because the judge is not meant to run as root. Set `BOUNTYGATE_MATHLIB` to a built project that depends on Mathlib to include the Mathlib tests.

Tested on Lean 4.37.1 with Mathlib 4.37.1. The Mathlib tests ran against its core tactic modules, not the whole library, so expect `vet` to be slower with `import Mathlib`.

Licensed under Apache 2.0.
