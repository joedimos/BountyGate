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

`vet`, `status` and `check` take `--json`, for use from other programs.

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
| `runs-code` | the file contains `#eval`, a macro, an `initialize` or anything else that can run code, and code can forge a report |
| `hidden-characters` | invisible characters, such as ones that reverse text, can show a reviewer something other than what Lean reads |
| `no-witness` | nobody has shown that the hypotheses can hold together |
| `unused-variable`, `ignored-argument` | often a typo or a missing hypothesis |
| `placeholder-definition`, `opaque-definition` | a definition that says nothing |
| `overridden-instance`, `custom-notation` | `+` or `<` may not mean what they normally do |
| `nat-subtraction`, `integer-division`, `division-by-zero`, `junk-value` | Lean's convention differs from the usual one, as in 2 - 5 = 0 on ℕ. There is no warning where the hypotheses rule the odd case out, as `b > 0` does for `a / b` |
| `wrapping-arithmetic` | types such as `Fin n` and `UInt8` start again from 0, so 200 + 100 = 44 |
| `exists-implies` | `∃ x, P x → Q x` where `∧` was probably meant |
| `already-proved` | the file already contains a proof |

A note called `undocumented-definition` needs no answer: it lists definitions without a docstring, which reviewers will have to work out for themselves.

To look for counterexamples, `vet` tries small values for every variable: numbers, lists, functions, relations, propositions, and whatever the constructors of your own types give. `--budget` sets how long it may search.

To answer `no-witness`, add a theorem called `<name>.witness`. The report prints the exact statement to use.

## The bounty file

`bounty.json` is self-contained: source, Lean and dependency versions, findings, accepted warnings, reviews and allowed axioms. The format is described in [`bounty.schema.json`](bountygate/bounty.schema.json).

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

`check` first vets the locked statement again, with the version of Lean it was locked with, and refuses to go on if the statement no longer passes. It does not trust the findings in the file.

It does not implement its own judge. It rebuilds the locked statement and hands both files to `lake comparator`, the judge that ships with Lean. That confirms the submission proves the same statement, uses only allowed axioms and passes the kernel, inside a sandbox. Tell solvers to copy the line with the theorem as it is: they may rename its bound variables, but the judge refuses a proof that renames a universe variable, even a correct one. `--paranoid` adds the independent kernels bundled with Lean.

`lock --axiom NAME` replaces the three standard axioms with your own list. `sorryAx` is always refused, and any other addition is shown by `status` and `check`.

## Limits

- **A clean report is not proof that the statement is right.** Automation misses subtle contradictions, such as ones that take induction to see, and it cannot know what you intended. That is what the reviews are for.
- **Lean files can run code while they compile, and that code can forge a report.** So `vet` first reads the file without running it and reports `runs-code` if it finds anything that could. Do not accept that warning for a file from someone you do not trust. The check errs on the side of reporting, but it is new, and nobody else has tried to break it yet. If strangers can post bounties, also run `vet` on your own server in a throwaway container.
- **The sandbox needs `bubblewrap`.** With it, code in a file has no network, cannot see home directories, gets no environment variables beyond `PATH` and the locale, and can only write to a temporary folder. Without it, `vet` prints a warning and the code runs with your permissions.
- **Memory and disk are not limited.** `--timeout` bounds the time, and a submission that runs out of it exits with 2, not 1. If strangers submit proofs, run `check` in a container or systemd scope with a memory limit. A submission that exceeds the limit is rejected, so leave honest ones enough room.
- **It does not handle money.** The reward is a label.

## Tests

```
python3 -m unittest discover tests
```

`tests/test_bounty.py` covers the rules about the bounty file and needs no Lean. `tests/test_corpus.py` vets the statements in `tests/corpus`, well over a hundred good and bad ones, and compares the findings. If `vet` gets one of yours wrong, add it there. Run the rest as an ordinary user, because the judge is not meant to run as root and its tests are skipped there. On Ubuntu 24.04 and later, `bubblewrap` may need `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`. Set `BOUNTYGATE_MATHLIB` to a built project that depends on Mathlib to include the Mathlib tests.

CI runs them on Lean 4.35.0, 4.37.0, 4.37.1 with Mathlib 4.37.1, and the latest stable release, which it also checks every week. The Mathlib tests use its core tactic modules, not the whole library, so expect `vet` to be slower with `import Mathlib`.

Licensed under Apache 2.0.
