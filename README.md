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

# 4. Judge a submission
bountygate check bounty.json solution.lean
```

`vet` and `lock` pick the theorem whose proof is `sorry`. If there are several, name one: `bountygate vet problem.lean Namespace.name`.

For a statement that imports Mathlib, add `--project path/to/project`, where the project is already built. The bounty file records the exact version of every dependency. A bounty can import the project's dependencies, but not the project's own files, because a solver would not have them.

Exit codes: 0 for clean, ready or accepted; 1 for blocked, not ready or rejected; 2 for an error, which is never a verdict on a proof.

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
| `unportable-name` | a `private` definition or an unnamed instance, which no submission can reproduce, so nobody could be paid |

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

A review approves the `terms`: a hash of everything in the file except the title, the reward and the reviews. If the allowed axioms, the Lean version, a finding or the source changes, earlier approvals stop counting. A rejection stands until the same person approves.

The file is not signed, so someone who can edit it can also edit the reviews. **When you publish a bounty, store its `terms` hash somewhere else**, and compare it with the one that `check --json` reports before you pay. `lock` and `status` print it too.

## How proofs are judged

`check` first vets the locked statement again, with the version of Lean it was locked with, and refuses to go on if the statement no longer passes. It does not trust the findings in the file.

It does not implement its own judge. It rebuilds the locked statement and hands both files to `lake comparator`, the judge that ships with Lean. That confirms the submission proves the same statement, uses only allowed axioms and passes the kernel, inside a sandbox. `--paranoid` adds the independent kernels bundled with Lean.

`lock --axiom NAME` replaces the three standard axioms with your own list. `sorryAx` is always refused, and any other addition is shown by `status` and `check`.

## Limits

- **A clean report is not proof that the statement is right.** Automation misses subtle contradictions, and it cannot know what you intended. That is what the reviews are for.
- **`vet` guards against mistakes, not hostile authors.** Lean files can run code while they compile. With `bubblewrap`, that code has no network, cannot see home directories, gets no environment variables beyond `PATH` and the locale, and can only write to a temporary folder. Without it, the tool prints a warning and the code runs with your permissions. Either way, a determined author could still forge a report. If strangers can post bounties, run `vet` on your own server in a throwaway container.
- **Memory and disk are not limited.** `--timeout` bounds the time. If strangers submit proofs, also run `check` in a container or systemd scope with a memory limit.
- **Reviews are not signed.** `--by` is only a name. A platform should fill it in from a logged-in account.
- **It does not handle money.** The reward is a label.
- **Files that use Lean's `module` keyword have not been tested.**

## Tests

```
python3 -m unittest discover tests
```

`tests/test_bounty.py` covers the rules about the bounty file and needs no Lean. Run the rest as an ordinary user, because the judge is not meant to run as root and its tests are skipped there. On Ubuntu 24.04 and later, `bubblewrap` may need `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`. Set `BOUNTYGATE_MATHLIB` to a built project that depends on Mathlib to include the Mathlib tests.

Tested on Lean 4.37.1 with Mathlib 4.37.1. The Mathlib tests ran against its core tactic modules, not the whole library, so expect `vet` to be slower with `import Mathlib`.

Licensed under Apache 2.0.
