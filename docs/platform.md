# Running a site for bounties

A Git repository can be the whole platform. People propose bounties in pull requests, GitHub checks each one, and the pages are rebuilt after every merge. There is no server, no database and no account to manage.

## The repository

```
bounties/squares.json         a bounty made by `bountygate lock`
bounties/squares.log.jsonl    its submissions, once there are any
signers.txt                   the reviewers you trust, in the format of ssh-keygen's allowed_signers
.github/workflows/bounties.yml
```

This is `.github/workflows/bounties.yml`. Under Settings, Pages, choose "GitHub Actions" as the source.

```yaml
name: bounties
on:
  pull_request:
  push:
    branches: [main]
  schedule:
    - cron: "17 3 * * *"  # deadlines pass without anybody changing a file

permissions:
  contents: read

jobs:
  check:
    runs-on: ubuntu-24.04
    steps:
      - uses: actions/checkout@v6
      - if: github.event_name == 'pull_request'
        uses: actions/checkout@v6
        with:
          ref: ${{ github.event.pull_request.base.sha }}
          path: before
      - uses: joedimos/BountyGate/setup@main
      - if: github.event_name == 'pull_request'
        # The signers come from `before`, because a pull request could add its own.
        run: bountygate site bounties --before before/bounties --vet --signers before/signers.txt
      - if: github.event_name != 'pull_request'
        run: bountygate site bounties -o public --title "Lean bounties" --signers signers.txt
      - if: github.event_name != 'pull_request'
        uses: actions/upload-pages-artifact@v5
        with:
          path: public

  publish:
    if: github.event_name != 'pull_request'
    needs: check
    runs-on: ubuntu-24.04
    permissions:
      pages: write
      id-token: write
    environment: github-pages
    steps:
      - uses: actions/deploy-pages@v5
```

For bounties that import Mathlib, build a project with the right version in an earlier step and add `--project`.

## A bounty's life

1. **Somebody proposes it.** They run `bountygate lock` and open a pull request with the file. The workflow vets it again, because the file could claim anything about itself, and compares. It refuses a statement that is already open or solved under another name.
2. **People review it.** Each review is another pull request with a signed review. Until there are enough, the site shows the bounty as "In review".
3. **Solvers hand in seals.** They send you the seal, for example in an issue. You run `bountygate submit` and commit the log, which publishes their receipt.
4. **A solver shows the proof.** You run `bountygate reveal` on a machine you trust, with `--verdict` and `--sign`, and commit the log.
5. **Somebody pays.** `bountygate submissions` exits with 0 once a winner is final. The signed verdict names the solver, the terms and the proof.

## What the checks cannot do for you

- **Only you may add to a log.** A pull request could add a line that says its author's proof was accepted. The check prints every line that is new, and refuses to lose old ones, but it cannot tell who wrote them. Do not merge changes to a `.log.jsonl` file that you did not make. A [`CODEOWNERS`](https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/customizing-your-repository/about-code-owners) file can enforce that.
- **Judge on a machine of your own**, not in a GitHub workflow. `reveal` runs a stranger's proof, in a sandbox that cannot see your files, and then signs the verdict with your key. That key should never be in a repository's secrets.
- **Keep the workflow on `pull_request`.** `pull_request_target` would give a stranger's Lean code a token that can write to the repository.

## Money

The site only shows what a poster promises. `lock --payment https://...` stores a link to a page where the reward is held or paid, and the link is part of the terms, so changing it voids the reviews.

Use a provider that is allowed to hold money for others. Holding it yourself, even for a short time, can make you a payment service, which needs a licence in many countries, and paying people can bring tax and identity checks with it. Ask a lawyer where you live before you do that.

Say in public, before the first bounty, who decides in a dispute, what happens to the reward if nobody solves the problem, and whether a proof that exploits a flaw in the statement counts. This tool makes such flaws rarer, but it cannot rule them out.
