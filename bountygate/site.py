"""A public list of bounties: checks a folder of them, and turns it into web pages.

The folder is the whole platform. Keep it in a Git repository, let people propose bounties in pull requests, and
publish the pages anywhere that serves files. There is no server, no account and no money here: a bounty can link to
a page at a payment provider, and a signed verdict says when to pay.

    <anything>.json          a bounty made by `bountygate lock`
    <anything>.log.jsonl     its submissions, if there are any"""

from __future__ import annotations

import datetime as dt
import html
import json
from pathlib import Path
from urllib.parse import urlsplit

from . import __version__, submissions
from .bounty import content_problems, count, is_signed, load, printable, problems, terms
from .lean import LeanError

SCHEMA = "bountygate-site/1"
STATES = {
    "open": "Open", "judging": "Being judged", "review": "In review", "won": "Solved", "closed": "Closed",
}


class Item:
    """One bounty in the folder."""

    def __init__(self, folder: Path, path: Path, signers, at: dt.datetime):
        self.name = path.relative_to(folder).as_posix()
        self.path, self.signers = path, signers
        self.bounty = load(path)
        self.terms = terms(self.bounty)
        self.wrong = content_problems(self.bounty)
        self.todo = problems(self.bounty, signers)
        self.log = submissions.Log(log_of(path))
        if self.log.entries and self.log.terms != self.terms:
            raise LeanError("its log of submissions belongs to other terms, so the bounty was changed after somebody handed in a seal")
        self.standing = submissions.standing(self.log, self.bounty, at)
        # Two bounties for one statement have the same id, so that is not enough for a name.
        self.page = f"{self.bounty['id']}-{self.terms.split(':')[1][:8]}.html"
        self.same: list[Item] = []
        self.state = self._state(at)

    def _state(self, at) -> str:
        if self.standing["winner"]:
            return "won" if self.standing["final"] else "judging"
        if self.todo:
            return "review"
        end = submissions.deadline(self.bounty)
        if end and at > end:
            return "judging" if any(s["state"] == "sealed" for s in self.standing["submissions"]) else "closed"
        return "open"

    @property
    def title(self) -> str:
        return self.bounty.get("title") or self.bounty["theorem"]


def log_of(path: Path) -> Path:
    return path.with_suffix(".log.jsonl")


def bounty_files(folder: Path) -> list[Path]:
    return [p for p in sorted(folder.rglob("*.json"))
            if not any(part.startswith(".") for part in p.relative_to(folder).parts)]


def read_folder(folder, signers=None, at: dt.datetime | None = None) -> tuple[list[Item], list[str]]:
    """The bounties in a folder, and what is wrong with it."""
    folder = Path(folder)
    if not folder.is_dir():
        raise LeanError(f"there is no folder {folder}")
    at = at or submissions.now()
    items, wrong = [], []
    for path in bounty_files(folder):
        try:
            item = Item(folder, path, signers, at)
        except (LeanError, OSError, UnicodeDecodeError) as e:
            wrong.append(f"{path.relative_to(folder).as_posix()}: {e}")
            continue
        items.append(item)
        wrong += [f"{item.name}: {w}" for w in item.wrong]
    by_statement: dict[str, list[Item]] = {}
    for item in items:
        by_statement.setdefault(item.bounty["fingerprint"], []).append(item)
    for same in by_statement.values():
        for item in same:
            item.same = [other for other in same if other is not item]
        # Nobody should pay twice for one proof, or for a proof that is public already. A bounty that closed without
        # a proof can be offered again.
        alive = [i for i in same if i.state not in ("won", "closed")]
        clash = alive + [i for i in same if i.state == "won"]
        if alive and len(clash) > 1:
            wrong.append("the same statement in " + " and ".join(
                i.name + (" (solved already)" if i.state == "won" else "") for i in clash))
        elif len({i.terms for i in same}) < len(same):
            wrong.append("the same bounty more than once, in " + " and ".join(i.name for i in same))
    for path in sorted(folder.rglob("*.log.jsonl")):
        if not path.with_name(path.name[:-len(".log.jsonl")] + ".json").exists():
            wrong.append(f"{path.relative_to(folder).as_posix()}: there is no bounty for this log")
    return items, wrong


def changes(before, folder) -> tuple[list[str], list[str], list[str]]:
    """Compare with an earlier copy of the folder. Returns the bounties that are new or have other terms, what must
    not happen, and what was added to the logs. Only the host may add to those, which nothing here can check."""
    before, folder = Path(before), Path(folder)
    wrong = []
    for old in sorted(before.rglob("*.log.jsonl")):
        name = old.relative_to(before)
        try:
            was, now = submissions.Log(old).entries, submissions.Log(folder / name).entries
        except LeanError:
            continue  # reported by `read_folder`, or was wrong before
        if now[:len(was)] != was:
            wrong.append(f"{name.as_posix()}: entries that were there before are missing or changed")
    added = []
    for path in sorted(folder.rglob("*.log.jsonl")):
        name = path.relative_to(folder)
        try:
            was, now = len(submissions.Log(before / name).entries), submissions.Log(path).entries
        except LeanError:
            continue
        for e in now[was:]:
            if e["kind"] == "seal":
                added.append(f"{name.as_posix()}: seal {e['number']} by {e['by']}")
            if e["kind"] == "reveal":
                added.append(f"{name.as_posix()}: seal {e['seal_number']} was opened, and the proof {'ACCEPTED' if e['accepted'] else 'rejected'}")
    new = []
    for path in bounty_files(folder):
        name = path.relative_to(folder)
        try:
            if not (before / name).exists() or terms(load(before / name)) != terms(load(path)):
                new.append(name.as_posix())
        except LeanError:
            new.append(name.as_posix())
    return new, wrong, added


def index(items: list[Item], at: dt.datetime) -> dict:
    """What other programs need, for example to look for a statement in the lists of several sites."""
    return {"schema": SCHEMA, "tool": f"bountygate {__version__}", "made": submissions.show_time(at), "bounties": [{
        "id": i.bounty["id"], "title": i.title, "state": i.state, "page": i.page, "file": "files/" + i.page.replace(".html", ".json"),
        "reward": i.bounty.get("reward"), "deadline": i.bounty.get("deadline"), "payment": i.bounty.get("payment"),
        "statement": i.bounty.get("statement", ""), "informal": i.bounty.get("informal"), "terms": i.terms,
        "fingerprint": i.bounty["fingerprint"], "winner": i.standing["winner"] if i.standing["final"] else None,
    } for i in items]}


# ---- Pages. Everything in a bounty may come from a stranger, so all of it goes through `t`.

def t(text) -> str:
    return html.escape(printable(str(text)))


def money(reward) -> str:
    return f"{reward['amount']:,} {reward['currency']}" if reward else "no reward"


def badge(item: Item) -> str:
    return f'<span class="state {item.state}">{STATES[item.state]}</span>'


def is_web_address(url: str) -> bool:
    try:
        parts = urlsplit(url)
        return parts.scheme == "https" and bool(parts.hostname) and "@" not in parts.netloc and url == printable(url) and " " not in url
    except ValueError:
        return False


def document(title: str, body: str, at: dt.datetime) -> str:
    # The policy keeps a browser from running or loading anything else, whatever ends up in the page.
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'self'; base-uri 'none'; form-action 'none'">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="referrer" content="no-referrer">
<title>{t(title)}</title>
<link rel="stylesheet" href="style.css">
</head>
<body>
<main>
{body}
</main>
<footer>
<p>Made by <a href="https://github.com/joedimos/BountyGate">bountygate</a> {__version__} on {at.day} {at:%B %Y at %H:%M} UTC.
This site holds no money. A reward is a promise by whoever posted the bounty.</p>
</footer>
</body>
</html>
"""


def front_page(title: str, items: list[Item], at: dt.datetime) -> str:
    order = list(STATES)
    items = sorted(items, key=lambda i: (order.index(i.state), -((i.bounty.get("reward") or {}).get("amount", 0)), i.title))
    cards = []
    for i in items:
        b = i.bounty
        words = f"<p>{t(b['informal'])}</p>" if "informal" in b else f"<p><code>{t(b.get('statement', ''))}</code></p>"
        facts = [badge(i), f"<strong>{t(money(b.get('reward')))}</strong>"]
        if b.get("deadline") and i.state in ("open", "review"):
            facts.append(f"until {t(b['deadline'][:10])}")
        if i.state == "won":
            facts.append(f"by {t(i.standing['winner']['by'])}")
        cards.append(f'<li>\n<h2><a href="{i.page}">{t(i.title)}</a></h2>\n{words}\n<p class="facts">{" ".join(facts)}</p>\n</li>')
    n = sum(i.state == "open" for i in items)
    listing = '<ul class="cards">\n' + "\n".join(cards) + "\n</ul>" if cards else "<p>There are no bounties yet.</p>"
    return document(title, f"""<header>
<h1>{t(title)}</h1>
<p>Theorems that somebody will pay to see proved in Lean. {count(n, "bounty") if n == 1 else f"{n} bounties"} open.</p>
</header>
{listing}""", at)


def bounty_page(site: str, i: Item, at: dt.datetime) -> str:
    b = i.bounty
    file = "files/" + i.page.replace(".html", ".json")
    out = [f'<nav><a href="index.html">{t(site)}</a></nav>', f"<header>\n<h1>{t(i.title)}</h1>",
           f'<p class="facts">{badge(i)} <strong>{t(money(b.get("reward")))}</strong>'
           + (f' until {t(b["deadline"][:16].replace("T", " "))} UTC' if b.get("deadline") else "") + "</p>\n</header>"]

    def section(title, *parts):
        out.append(f"<section>\n<h2>{title}</h2>\n" + "\n".join(p for p in parts if p) + "\n</section>")

    if i.same:
        links = ", ".join(f'<a href="{o.page}">{t(o.title)}</a> ({STATES[o.state].lower()})' for o in i.same)
        out.append(f'<p class="note">Another bounty here asks for exactly the same statement: {links}.</p>')
    if i.standing["winner"]:
        w = i.standing["winner"]
        out.append(f'<p class="note">{t(w["by"])} ' + ("solved this." if i.standing["final"] else
                   "has a correct proof, but somebody who was earlier can still show theirs.") + "</p>")
    if i.todo and i.state == "review":
        section("Not open yet", "<ul>" + "".join(f"<li>{t(p)}</li>" for p in i.todo) + "</ul>")
    section("The problem", f"<p>{t(b['informal'])}</p>" if "informal" in b else "",
            f'<pre class="wrap">{t(b.get("statement", ""))}</pre>')
    if b.get("examples"):
        section("What the definitions accept and refuse", "<ul>" + "".join(
            f"<li><code>{t(e['statement'])}</code>{'' if e['status'] == 'holds' else ' (' + t(e['status']) + ')'}</li>" for e in b["examples"]) + "</ul>")
    section("The Lean file", f"<pre>{t(b['source'].strip())}</pre>",
            f"<p>Lean {t(b['environment']['lean'])}" + "".join(
                f", {t(p['name'])} {t(str(p.get('inputRev') or p.get('rev') or '')[:12])}" for p in b["environment"]["packages"]) + "</p>")
    if b["accepted"]:
        section("What to know before you start", "<dl>" + "".join(
            f"<dt>{t(code)}</dt><dd>{t(reason)}</dd>" for code, reason in b["accepted"].items()) + "</dl>")
    if b["reviews"]:
        def signed(r):
            return "" if not i.signers else " (signed)" if is_signed(r, i.signers) else " (not signed)"
        section("How reviewers read it", "".join(
            f"<blockquote><p>{t(r['reads_as'])}</p><footer>{t(r['by'])}, {t(r['date'])}: "
            f"{'approved' if r['verdict'] == 'approve' else 'REJECTED'}{signed(r)}"
            f"{'' if r.get('terms') == i.terms else ', for other terms'}</footer></blockquote>" for r in b["reviews"]))
    if i.state == "open":
        days = submissions.reveal_days(b)
        section("Take part",
                f'<p>Download <a href="{file}" download="bounty.json">the bounty file</a>, prove the theorem in <code>solution.lean</code>, and run</p>',
                f"<pre>pip install git+https://github.com/joedimos/BountyGate\nbountygate check bounty.json solution.lean --terms {i.terms}\n"
                "bountygate seal bounty.json solution.lean --by \"Your name\"</pre>",
                f"<p>Send the seal in to put your claim on record. It does not show your proof. "
                f"Then you have {count(days, 'day')} to send the proof itself.</p>")
    if i.standing["submissions"]:
        rows = "".join(f"<tr><td>{s['number']}</td><td>{t(s['time'][:16].replace('T', ' '))}</td><td>{t(s['by'])}</td><td>{s['state']}</td></tr>"
                       for s in i.standing["submissions"])
        section("Submissions", f'<div class="wide"><table><thead><tr><th>Seal</th><th>Received (UTC)</th><th>From</th><th>State</th></tr></thead><tbody>{rows}</tbody></table></div>',
                f'<p>Head of the log: <code>{t(i.log.head)}</code></p>')
    link = b.get("payment")
    if link and is_web_address(link):
        section("Payment", f'<p>The reward is handled at <a href="{t(link)}" rel="nofollow noopener noreferrer">{t(urlsplit(link).hostname)}</a>, not here.</p>')
    section("Fingerprints", f"<dl><dt>Terms</dt><dd><code>{i.terms}</code></dd><dt>Statement</dt><dd><code>{t(b['fingerprint'])}</code></dd></dl>")
    return document(f"{i.title} · {site}", "\n".join(out), at)


STYLE = """:root { color-scheme: light dark; --ink: #1c1d22; --soft: #5b5e6a; --paper: #fbfaf7; --card: #ffffff; --line: #dedbd2; --link: #1f4fa3;
  --open: #17663a; --judging: #8a5300; --review: #5b5e6a; --won: #1f4fa3; --closed: #8c2f2f; }
@media (prefers-color-scheme: dark) { :root { --ink: #e9e8e3; --soft: #a5a7b2; --paper: #16171b; --card: #1e2025; --line: #363943;
  --link: #9bbcf5; --open: #7fd3a1; --judging: #f0bd6c; --review: #a5a7b2; --won: #9bbcf5; --closed: #f0a0a0; } }
* { box-sizing: border-box; }
body { margin: 0; background: var(--paper); color: var(--ink); font: 1.0625rem/1.6 Georgia, "Times New Roman", serif; }
main, body > footer { max-width: 46rem; margin: 0 auto; padding: 0 1.25rem; }
main { padding-top: 2.5rem; }
h1, h2 { line-height: 1.25; text-wrap: balance; overflow-wrap: anywhere; }
h1 { font-size: 2rem; margin: 0 0 .5rem; }
h2 { font-size: 1.25rem; margin: 0 0 .5rem; }
section { margin: 2.25rem 0; }
a { color: var(--link); }
nav { margin-bottom: 1.5rem; }
p, li, dd { overflow-wrap: anywhere; }
.cards { list-style: none; margin: 2rem 0; padding: 0; display: grid; gap: 1rem; }
.cards li { background: var(--card); border: 1px solid var(--line); border-radius: .5rem; padding: 1.1rem 1.25rem; }
.cards p { margin: .35rem 0; }
.facts { display: flex; flex-wrap: wrap; gap: .25rem .9rem; align-items: baseline; color: var(--soft); font-variant-numeric: tabular-nums; }
.facts strong { color: var(--ink); }
.state { font-weight: bold; }
.state::before { content: ""; display: inline-block; width: .6em; height: .6em; border-radius: 50%; background: currentColor; margin-right: .4em; }
.open { color: var(--open); } .judging { color: var(--judging); } .review { color: var(--review); } .won { color: var(--won); } .closed { color: var(--closed); }
.note { border: 1px solid var(--line); border-radius: .5rem; background: var(--card); padding: .75rem 1rem; }
code, pre { font: .875rem/1.55 ui-monospace, "JuliaMono", "DejaVu Sans Mono", Menlo, Consolas, monospace; unicode-bidi: isolate; }
pre { overflow-x: auto; background: var(--card); border: 1px solid var(--line); border-radius: .5rem; padding: .9rem 1rem; margin: .75rem 0; }
pre.wrap { white-space: pre-wrap; }
blockquote { margin: 0 0 1.25rem; }
blockquote p { margin: 0; }
blockquote footer { color: var(--soft); font-size: .9375rem; }
dt { font-weight: bold; } dd { margin: 0 0 .6rem; }
.wide { overflow-x: auto; }
table { border-collapse: collapse; width: 100%; font-variant-numeric: tabular-nums; }
th, td { text-align: left; padding: .4rem .9rem .4rem 0; border-bottom: 1px solid var(--line); }
body > footer { color: var(--soft); font-size: .9375rem; border-top: 1px solid var(--line); margin-top: 3rem; padding-bottom: 2rem; }
"""


def write(items: list[Item], output, title: str, at: dt.datetime | None = None):
    """Write the pages into `output`. Other files that are there stay."""
    at, output = at or submissions.now(), Path(output)
    (output / "files").mkdir(parents=True, exist_ok=True)
    pages = {"style.css": STYLE, "index.html": front_page(title, items, at),
             "bounties.json": json.dumps(index(items, at), indent=2, ensure_ascii=False) + "\n"}
    for i in items:
        pages[i.page] = bounty_page(title, i, at)
        pages["files/" + i.page.replace(".html", ".json")] = i.path.read_text(encoding="utf-8")
        if i.log.entries:
            pages["files/" + i.page.replace(".html", ".log.jsonl")] = i.log.path.read_text(encoding="utf-8")
    for name, text in pages.items():
        (output / name).write_text(text, encoding="utf-8")
