#!/usr/bin/env python3
"""Copies Pocket Pick feedback from the Discord server into GitHub issues. Runs hourly in GitHub Actions
(.github/workflows/feedback.yml), standard library only.

What it does each run:
- Forum posts in #bugs and #ideas become issues (label bug or idea from the forum, plus "from discord"; #bugs was
  #feedback, where a Bug, Idea or Tip tag set the label, and old posts keep theirs). The bot
  answers in the post "Logged as #N" and sets the Logged tag. Edits and later replies in the post follow into the issue.
  The post's thumbs-up count (without the poster and the bot) goes into the issue, with the "3+ agree" label from 3 on.
  A closed issue gets an answer in the post (Done or Not planned tag); a reopened one is answered too. A post deleted in
  Discord is blanked and closed on GitHub (GitHub keeps the old text in the issue's edit history). Labels set on GitHub
  stay; the kind label changes only when the post's tag changes in Discord.
- Notes posted with "Post to developer" in 1.3 and older (webhook messages in #app-notes; since 1.4 no build posts
  notes, but one queued offline in 1.3 can still arrive) become issues labelled tip and "from app".
- Tip votes from the app (the same channel): the newest vote per tester and tip counts. A tip with a dislike gets its own
  issue ("tip vote"); one "Tip votes" issue lists every voted tip.

Privacy: nothing that names a person reaches GitHub. No Discord names, user ids or mentions, no tester ids or nicknames
from the app, no screenshots or links to them (the issue says how many the post has; they stay in Discord). Riot ID
shaped words, typed @names and e-mail addresses are masked. The log prints counts and issue numbers only, never text: the Actions log of a public repo is public.

State lives in the issues themselves: a hidden marker at the end of each body (see MARK). Running twice is harmless.

Environment: DISCORD_BOT_TOKEN, GITHUB_TOKEN, GITHUB_REPOSITORY (owner/name). Server ids: config.json next to this file,
written by the setup script (scripts/discord/setup_server.py in the app repo). `--dry-run` reads only and prints the
planned writes (as counts and kinds).
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from typing import Any

DISCORD = "https://discord.com/api/v10"
GITHUB = "https://api.github.com"
MARK = re.compile(r"<!-- pp-sync (\{.*?\}) -->")
THUMBS = "\U0001F44D"
AGREE_LABEL = "3+ agree"
AGREE_MIN = 3
FROM_DISCORD = "from discord"
FROM_APP = "from app"
TIP_VOTE = "tip vote"
TIP_SUGGESTION = "tip suggestion"
LABELS = {  # name: (colour, description)
    "bug": ("d73a4a", "Something isn't working"),
    "tip": ("f2c14e", "A matchup tip that is wrong, missing or new"),
    "idea": ("5b95ff", "Something Pocket Pick could do"),
    FROM_DISCORD: ("5865f2", "Copied from the Discord feedback forum"),
    FROM_APP: ("3ecf8e", "Sent from inside the app"),
    TIP_VOTE: ("b86bff", "Likes and dislikes of a tip in the app"),
    TIP_SUGGESTION: ("e0a93a", "A tip suggested in #tip-suggestions on Discord"),
    AGREE_LABEL: ("ff9440", "Three or more testers agree"),
}
TAG_LABEL = {"Bug": "bug", "Tip": "tip", "Idea": "idea"}
# #tip-suggestions: the tip's topic (the app's own topics) or Fix; it goes into the body, the label is "tip suggestion"
TIP_KINDS = ("Trade", "Danger", "Combo", "Powerspike", "Macro", "Build", "Fix")
STATUS_TAGS = ("Logged", "Done", "Not planned")
MAX_BODY = 60000
MAX_NEW_APP_ISSUES = 20


def log(*parts):
    print(*parts, flush=True)


def safe_error(e: BaseException) -> str:
    """An error for the public log: our own HTTP errors name method, path and status only; any other error only its
    type and where it happened, never its message (a message could quote feedback text)."""
    if isinstance(e, RuntimeError) and getattr(e, "safe", False):
        return str(e)
    tb = e.__traceback__
    while tb and tb.tb_next:
        tb = tb.tb_next
    where = f" at line {tb.tb_lineno}" if tb else ""
    return f"{type(e).__name__}{where}"


class HttpFailure(RuntimeError):
    safe = True


# ---------------------------------------------------------------- HTTP

class Http:
    """One JSON request. Kept apart so tests can replace it."""

    def __init__(self, auth: dict[str, str]):
        self.auth = auth

    def __call__(self, method: str, url: str, body=None, ok404=False) -> Any:
        data = None if body is None else json.dumps(body).encode()
        headers = {"User-Agent": "DiscordBot (https://github.com/JoeyKiss/draft-helper-releases, 1)",
                   "Accept": "application/json", **self.auth}
        if data is not None:
            headers["Content-Type"] = "application/json"
        for attempt in range(6):
            req = urllib.request.Request(url, data=data, method=method, headers=headers)
            try:
                with urllib.request.urlopen(req, timeout=30) as r:
                    raw = r.read()
                    if r.headers.get("X-RateLimit-Remaining") == "0" and "discord.com" in url:
                        time.sleep(float(r.headers.get("X-RateLimit-Reset-After", "1")))
                    return json.loads(raw) if raw else None
            except urllib.error.HTTPError as e:
                if e.code == 404 and ok404:
                    return None
                if e.code == 429 or (e.code == 403 and "api.github.com" in url and e.headers.get("Retry-After")):
                    wait = float(e.headers.get("Retry-After") or 2)
                    try:
                        wait = max(wait, float(json.loads(e.read()).get("retry_after", 0)))
                    except Exception:
                        pass
                    time.sleep(min(wait, 60) + 0.5)
                    continue
                # a POST is not repeated: a 502 may still have made the issue or message, and the next run sees it
                if e.code >= 500 and attempt < 3 and method != "POST":
                    time.sleep(2 * (attempt + 1))
                    continue
                # the path only: a URL never holds a secret here, but message bodies might hold text
                raise HttpFailure(f"{method} {urllib.parse.urlparse(url).path} -> HTTP {e.code}") from None
            except (urllib.error.URLError, TimeoutError, ConnectionError) as e:
                if attempt < 3 and method != "POST":
                    time.sleep(2 * (attempt + 1))
                    continue
                raise HttpFailure(f"{method} {urllib.parse.urlparse(url).path}: network error "
                                  f"{type(getattr(e, 'reason', e)).__name__}") from None
        raise HttpFailure(f"{method} {urllib.parse.urlparse(url).path}: rate limited too often")


# ---------------------------------------------------------------- text helpers

def clip(s: str, n: int) -> str:
    return s if len(s) <= n else s[: n - 3].rstrip() + "..."


# A Riot ID: a game name of 3 to 16 characters, spaces allowed ("Hide on bush#KR1"), and a tag of 3 to 5 letters or
# digits, also as the client shows it with a space before the # ("Faker #KR1"). It may take a word too many in front.
RIOT_ID = re.compile(r"(?<![\w#])[^\s#@<>()\[\]`|][^\n#@<>()\[\]`|]{1,15}?\s?#[A-Za-z0-9]{3,5}\b")
# a pasted link to a picture uploaded to Discord: screenshots stay in Discord
DISCORD_FILE = re.compile(r"<?https?://(?:cdn\.discordapp\.com|media\.discordapp\.net)/\S+?>?(?=\s|$)")
EMAIL = re.compile(r"[\w.+-]+@[\w-]+(?:\.[\w-]+)+")
# a typed @name that Discord did not turn into a mention (a mention is <@id>, handled first); not an e-mail address
TYPED_NAME = re.compile(r"(?<![\w.])@(?!someone\b|role\b)[\w.]+")
ID = re.compile(r"^[A-Za-z0-9_.:-]{1,64}$")  # the app's tip and note ids (votes.rs valid_id)


def stamp(m) -> str:
    try:
        return time.strftime("%Y-%m-%d %H:%M UTC", time.gmtime(int(m.group(1))))
    except (OverflowError, OSError, ValueError):  # a typed <t:99999999999999999999> must not stop the run
        return "(a date)"


def clean(text: str) -> str:
    """Discord text made safe for a public issue: no mentions or ids, no GitHub pings, no Riot IDs, no fake marker."""
    t = text if isinstance(text, str) else ""
    t = re.sub(r"<@!?\d+>", "@someone", t)
    t = re.sub(r"<@&\d+>", "@role", t)
    t = re.sub(r"<#\d+>", "#channel", t)
    t = re.sub(r"<a?:(\w+):\d+>", r":\1:", t)
    t = re.sub(r"<t:(\d+)(:\w)?>", stamp, t)
    t = DISCORD_FILE.sub("(picture link, stays in Discord)", t)
    t = RIOT_ID.sub("[Riot ID removed]", t)
    t = EMAIL.sub("[e-mail removed]", t)
    t = TYPED_NAME.sub("@someone", t)
    t = re.sub(r"@(?=\w)", "@\u200b", t)  # no GitHub @mention
    t = t.replace("<!--", "&lt;!--").replace("-->", "--&gt;")
    return t.strip()


def safe_key(value) -> str:
    """An id from a webhook message as a marker key: kept when it looks like the app's ids, else hashed (a crafted id
    must not break the hidden marker)."""
    s = str(value)
    return s if ID.match(s) else "h-" + digest("key", s)


def quote(text: str) -> str:
    return "\n".join("> " + line for line in text.split("\n")) if text else "> (no text)"


def digest(*parts) -> str:
    return hashlib.sha256(json.dumps(parts, ensure_ascii=False, sort_keys=True).encode()).hexdigest()[:16]


def marker(state: dict) -> str:
    return f"<!-- pp-sync {json.dumps(state, separators=(',', ':'), sort_keys=True)} -->"


def read_marker(body: str | None) -> dict | None:
    m = MARK.search(body or "")
    if not m:
        return None
    try:
        return json.loads(m.group(1))
    except ValueError:
        return None


def snowflake_time(sid: str) -> float:
    return ((int(sid) >> 22) + 1420070400000) / 1000


# ---------------------------------------------------------------- Discord and GitHub

class Discord:
    def __init__(self, http):
        self.h = http

    def get(self, path, ok404=False):
        return self.h("GET", DISCORD + path, ok404=ok404)

    def me(self):
        return self.get("/users/@me")

    def guild(self, gid):
        return self.get(f"/guilds/{gid}")

    def forum_threads(self, gid, forum):
        threads = {t["id"]: t for t in self.get(f"/guilds/{gid}/threads/active")["threads"] if t.get("parent_id") == forum}
        before = None
        while True:
            q = "?limit=100" + (f"&before={urllib.parse.quote(before)}" if before else "")
            page = self.get(f"/channels/{forum}/threads/archived/public{q}")
            for t in page["threads"]:
                threads.setdefault(t["id"], t)
            if not page.get("has_more") or not page["threads"]:
                break
            before = page["threads"][-1]["thread_metadata"]["archive_timestamp"]
        return threads

    def channel(self, cid):
        return self.get(f"/channels/{cid}", ok404=True)

    def message(self, cid, mid):
        return self.get(f"/channels/{cid}/messages/{mid}", ok404=True)

    def messages_after(self, cid, after):
        out = []
        while True:
            page = self.get(f"/channels/{cid}/messages?limit=100&after={after}")
            if not page:
                break
            out += page
            after = max(page, key=lambda m: int(m["id"]))["id"]
            if len(page) < 100:
                break
        return sorted(out, key=lambda m: int(m["id"]))

    def all_messages(self, cid):
        out, before = [], None
        while True:
            page = self.get(f"/channels/{cid}/messages?limit=100" + (f"&before={before}" if before else ""))
            if not page:
                break
            out += page
            before = min(page, key=lambda m: int(m["id"]))["id"]
            if len(page) < 100:
                break
        return sorted(out, key=lambda m: int(m["id"]))

    def reactors(self, cid, mid, emoji=THUMBS):
        ids, after = [], None
        while True:
            q = "?limit=100" + (f"&after={after}" if after else "")
            page = self.get(f"/channels/{cid}/messages/{mid}/reactions/{urllib.parse.quote(emoji)}{q}", ok404=True) or []
            ids += [u["id"] for u in page]
            if len(page) < 100:
                return ids
            after = page[-1]["id"]

    def wake(self, thread):
        """An archived post takes no reply or tag change: unarchive it first (it archives itself again later)."""
        if thread.get("thread_metadata", {}).get("archived"):
            self.h("PATCH", DISCORD + f"/channels/{thread['id']}", {"archived": False})
            thread["thread_metadata"]["archived"] = False

    def send(self, cid, content):
        return self.h("POST", DISCORD + f"/channels/{cid}/messages",
                      {"content": content, "allowed_mentions": {"parse": []}})

    def set_tags(self, thread, tags):
        return self.h("PATCH", DISCORD + f"/channels/{thread}", {"applied_tags": tags[:5]})


class GitHub:
    def __init__(self, http, repo):
        self.h, self.repo = http, repo

    def url(self, path):
        return f"{GITHUB}/repos/{self.repo}{path}"

    def issues(self):
        out = {}
        for label in (FROM_DISCORD, FROM_APP):
            page = 1
            while True:
                q = urllib.parse.urlencode({"state": "all", "labels": label, "per_page": 100, "page": page})
                batch = self.h("GET", self.url(f"/issues?{q}"))
                for i in batch:
                    if "pull_request" not in i:
                        out[i["number"]] = i
                if len(batch) < 100:
                    break
                page += 1
        return list(out.values())

    def ensure_labels(self):
        have, page = set(), 1
        while True:
            batch = self.h("GET", self.url(f"/labels?per_page=100&page={page}"))
            have |= {l["name"] for l in batch}
            if len(batch) < 100:
                break
            page += 1
        for name, (colour, desc) in LABELS.items():
            if name not in have:
                self.h("POST", self.url("/labels"), {"name": name, "color": colour, "description": desc})

    def create(self, title, body, labels):
        issue = self.h("POST", self.url("/issues"), {"title": title, "body": body, "labels": labels})
        time.sleep(1)  # GitHub's limit on creating content quickly
        return issue

    def update(self, number, **fields):
        return self.h("PATCH", self.url(f"/issues/{number}"), fields)

    def comment(self, number, body):
        r = self.h("POST", self.url(f"/issues/{number}/comments"), {"body": body})
        time.sleep(1)
        return r


class DryRun:
    """Wraps an Http: reads go through, writes are counted and not sent."""

    def __init__(self, http):
        self.http, self.writes = http, []
        self._n = 900000

    def __call__(self, method, url, body=None, ok404=False):
        if method == "GET":
            return self.http(method, url, body, ok404)
        path = urllib.parse.urlparse(url).path
        kind = re.sub(r"/\d+", "/{id}", path)
        self.writes.append(f"{method} {kind}")
        self._n += 1
        return {"number": self._n, "id": str(self._n), "html_url": f"(dry run #{self._n})", "state": "open",
                "state_reason": None, "labels": [], "body": (body or {}).get("body", "") if isinstance(body, dict) else ""}


# ---------------------------------------------------------------- the sync

class Sync:
    def __init__(self, discord: Discord, github: GitHub, cfg: dict, issue_url_base: str):
        self.d, self.g, self.cfg = discord, github, cfg
        self.issue_url_base = issue_url_base
        self.counts: dict[str, int] = {}
        self.by_key: dict[tuple[str, str], dict] = {}
        self.bot_id = ""
        self.owner_id = ""
        self.cur: dict = {}
        self.new_app_issues = 0

    def count(self, what):
        self.counts[what] = self.counts.get(what, 0) + 1

    def load(self):
        self.bot_id = self.d.me()["id"]
        self.owner_id = self.d.guild(self.cfg["guild"])["owner_id"]
        for issue in self.g.issues():
            st = read_marker(issue.get("body"))
            if st and st.get("src") and st.get("key"):
                self.by_key[(st["src"], st["key"])] = {"issue": issue, "state": st}

    def save_state(self, entry, body_without_marker=None, **fields):
        """Rewrites the issue body with new state (and new text when given)."""
        issue, st = entry["issue"], {**entry["state"]}
        st.update(fields)
        body = body_without_marker if body_without_marker is not None else MARK.sub("", issue.get("body") or "").rstrip()
        new = f"{body}\n{marker(st)}"
        updated = self.g.update(issue["number"], body=new)
        entry["state"] = st
        issue["body"] = new
        return updated

    # ---- forum posts

    def forums(self):
        """The forums this job reads: #bugs (once #feedback, same id), #ideas and #tip-suggestions once the setup has
        made them. A post without a kind tag takes its forum's kind: Bug in #bugs, Idea in #ideas."""
        out = [{"id": self.cfg["forum"], "tags": self.cfg["tags"], "kinds": tuple(TAG_LABEL), "kind_label": TAG_LABEL,
                "kind": "Bug" if self.cfg.get("ideas_forum") else "", "extra": [], "head": "Discord feedback", "title": "Feedback"}]
        if self.cfg.get("ideas_forum"):
            out.append({"id": self.cfg["ideas_forum"], "tags": self.cfg.get("ideas_tags", {}), "kinds": ("Idea",),
                        "kind_label": {"Idea": "idea"}, "kind": "Idea", "extra": [], "head": "Discord idea", "title": "Idea"})
        if self.cfg.get("tip_forum"):
            out.append({"id": self.cfg["tip_forum"], "tags": self.cfg.get("tip_tags", {}), "kinds": TIP_KINDS,
                        "kind_label": {}, "extra": [TIP_SUGGESTION], "head": "Tip suggestion", "title": "Tip suggestion"})
        return out

    def tag_names(self, thread):
        ids = {v: k for k, v in self.cur["tags"].items()}
        return [ids[t] for t in thread.get("applied_tags", []) if t in ids]

    def forum_body(self, text, kind, agree, shots):
        bits = [self.cur["head"], kind or "no tag",
                f"agreed by {agree} tester{'s' if agree != 1 else ''}" if agree else "no agrees yet"]
        if shots:
            bits.append(f"{shots} screenshot{'s' if shots != 1 else ''} in the Discord post (private)")
        return f"{clean(text) or '(no text)'}\n\n---\n{' · '.join(bits)}"

    def agree_count(self, thread_id, author_id):
        users = self.d.reactors(thread_id, thread_id)
        return len([u for u in users if u not in (author_id, self.bot_id)])

    def labels_for(self, kind, agree, extra):
        kl = self.cur["kind_label"]
        labels = [kl[kind]] if kind in kl else []
        labels.append(extra)
        labels += self.cur["extra"]
        if agree >= AGREE_MIN:
            labels.append(AGREE_LABEL)
        return labels

    @staticmethod
    def label_names(issue):
        return [l["name"] if isinstance(l, dict) else l for l in issue.get("labels", [])]

    def merged_labels(self, issue, old_kind, kind, agree):
        """The issue's labels with this job's changes only: the agree label follows the count, the kind label changes
        only when the Discord tag changed. Labels the developer set or changed on GitHub stay."""
        have = self.label_names(issue)
        out = [l for l in have if l != AGREE_LABEL]
        kl = self.cur["kind_label"]
        if kind != old_kind:
            out = [l for l in out if l != kl.get(old_kind)]
            if kind in kl and kl[kind] not in out:
                out.append(kl[kind])
        for must in [FROM_DISCORD, *self.cur["extra"]]:
            if must not in out:
                out.append(must)
        if agree >= AGREE_MIN:
            out.append(AGREE_LABEL)
        return out

    def set_status(self, thread, status):
        tags = self.cur["tags"]
        keep = [t for t in thread.get("applied_tags", []) if t not in {tags.get(s) for s in STATUS_TAGS}]
        if status and status in tags:
            keep.append(tags[status])
        if sorted(keep) != sorted(thread.get("applied_tags", [])):
            self.d.wake(thread)
            self.d.set_tags(thread["id"], keep)
            thread["applied_tags"] = keep

    def forum(self):
        seen = set()
        for f in self.forums():
            self.cur = f
            threads = self.d.forum_threads(self.cfg["guild"], f["id"])
            seen |= set(threads)
            self.forum_threads(threads)
        # posts deleted with their whole thread
        for (src, key), entry in list(self.by_key.items()):
            if src == "forum" and key not in seen and not entry["state"].get("deleted") \
                    and entry["issue"]["state"] == "open" and self.d.channel(key) is None:
                self.mark_deleted(entry)

    def forum_threads(self, threads):
        for tid, thread in sorted(threads.items(), key=lambda kv: int(kv[0])):
            entry = self.by_key.get(("forum", tid))
            if entry and entry["state"].get("deleted"):
                continue
            if int(thread.get("flags") or 0) & 2 and entry is None:
                continue  # the pinned guide post ("How to post feedback") is not feedback
            starter = self.d.message(tid, tid)
            if starter is None:
                if entry:
                    self.mark_deleted(entry)
                continue
            try:
                self.forum_post(thread, starter, entry)
            except Exception as e:  # one locked or broken post must not stop the others
                log(f"post {tid} skipped: {safe_error(e)}")
                self.count("posts with errors")

    def forum_post(self, thread, starter, entry):
        tid = thread["id"]
        kinds = [k for k in self.tag_names(thread) if k in self.cur["kinds"]]
        kind = kinds[0] if kinds else self.cur.get("kind", "")
        if not kinds and entry and entry["state"].get("kind"):
            kind = entry["state"]["kind"]  # logged in #feedback with a Bug or Idea tag, which #bugs no longer has
        author = starter["author"]["id"]
        agree = self.agree_count(tid, author)
        shots = len(starter.get("attachments", []))
        title = clip(clean(thread.get("name", "")) or self.cur["title"], 200)
        body = self.forum_body(starter.get("content", ""), kind, agree, shots)
        h = digest(title, body)
        if entry is None:
            st = {"src": "forum", "key": tid, "h": h, "last": tid, "logged": False, "closed": "", "kind": kind}
            issue = self.g.create(title, f"{body}\n{marker(st)}", self.labels_for(kind, agree, FROM_DISCORD))
            entry = self.by_key[("forum", tid)] = {"issue": issue, "state": st}
            self.count("forum issues created")
        else:
            old_kind = entry["state"].get("kind", kind)
            labels = self.merged_labels(entry["issue"], old_kind, kind, agree)
            if entry["state"].get("h") != h or old_kind != kind:
                self.g.update(entry["issue"]["number"], title=title, labels=labels)
                entry["issue"]["labels"] = labels
                self.save_state(entry, body, h=h, kind=kind)
                self.count("forum issues updated")
            elif sorted(labels) != sorted(self.label_names(entry["issue"])):
                self.g.update(entry["issue"]["number"], labels=labels)
                entry["issue"]["labels"] = labels
                self.count("forum issues updated")
        issue, st = entry["issue"], entry["state"]
        n, url = issue["number"], issue.get("html_url") or f"{self.issue_url_base}/{issue['number']}"
        if not st.get("logged"):
            self.d.wake(thread)
            self.d.send(tid, f"Logged as #{n} on GitHub: <{url}>\nYou get a reply here when it is done.")
            self.save_state(entry, logged=True)  # before the tag: a failed tag change must not repeat the reply
            self.set_status(thread, "Logged")
            self.count("logged replies")
        self.replies(thread, author, entry)
        self.closure(thread, entry)
        # the status tag follows the saved state, so a tag change that failed in an earlier run is made now
        self.set_status(thread, {"done": "Done", "not planned": "Not planned"}.get(entry["state"].get("closed")) or "Logged")

    def replies(self, thread, author, entry):
        tid, st = thread["id"], entry["state"]
        new = self.d.messages_after(tid, st.get("last") or tid)
        if not new:
            return
        done = None
        try:
            for m in new:
                if m["author"]["id"] != self.bot_id and m.get("type") in (0, 19):
                    text, shots = clean(m.get("content", "")), len(m.get("attachments", []))
                    if text or shots:
                        who = ("The poster" if m["author"]["id"] == author
                               else "The developer" if m["author"]["id"] == self.owner_id else "Another tester")
                        extra = f"\n\n({shots} screenshot{'s' if shots != 1 else ''} in the Discord post)" if shots else ""
                        self.g.comment(entry["issue"]["number"],
                                       f"**{who} wrote in Discord:**\n\n{clip(text, MAX_BODY) or '(picture only)'}{extra}")
                        self.count("replies copied")
                done = m["id"]
        finally:  # the replies copied so far are remembered even when a later one fails, so none is copied twice
            if done:
                self.save_state(entry, last=done)

    def closure(self, thread, entry):
        issue, st = entry["issue"], entry["state"]
        n, url = issue["number"], issue.get("html_url") or f"{self.issue_url_base}/{issue['number']}"
        if issue["state"] == "closed" and not st.get("closed"):
            how = "done" if issue.get("state_reason") in (None, "completed") else "not planned"
            self.d.wake(thread)
            if how == "done":
                self.d.send(thread["id"], f"Done in #{n}. It comes with the next update.")
            else:
                self.d.send(thread["id"], f"Closed in #{n} without a change. The reason is in the issue: <{url}>")
            self.save_state(entry, closed=how)  # before the tag: a failed tag change must not repeat the reply
            self.set_status(thread, "Done" if how == "done" else "Not planned")
            self.count("closed replies")
        elif issue["state"] == "open" and st.get("closed"):
            self.d.wake(thread)
            self.d.send(thread["id"], f"Reopened in #{n}.")
            self.save_state(entry, closed="")
            self.set_status(thread, "Logged")
            self.count("reopened replies")

    def mark_deleted(self, entry):
        # "in Discord": the poster or a moderator may have deleted it
        self.g.update(entry["issue"]["number"], title="Deleted in Discord", state="closed", state_reason="not_planned")
        self.save_state(entry, "The post was deleted in Discord.", deleted=True)
        entry["issue"]["state"] = "closed"
        self.count("deleted posts blanked")

    # ---- the app's notes and votes (webhook messages in #app-notes)

    def app(self):
        msgs = [m for m in self.d.all_messages(self.cfg["app_notes"]) if m.get("webhook_id")]
        notes, votes, info = {}, {}, {}
        for m in msgs:
            try:  # anyone holding the webhook can post: a message of another shape is skipped, never stops the run
                items = list(parse_app_message(m.get("content", "")))
            except Exception as e:
                log(f"app message {m.get('id')} skipped: {safe_error(e)}")
                self.count("app messages skipped")
                continue
            for kind, item in items:
                if kind == "vote":
                    votes[(item["tester"], item["id"])] = item["vote"]
                    if item.get("label") or item.get("excerpt"):
                        info[item["id"]] = (item.get("label", ""), item.get("excerpt", ""))
                elif kind == "note":
                    # the app's note id ("u-" and the post time) is unique on its own; no tester id goes into the key
                    nid = item["note"].get("id")
                    key = safe_key(nid) if nid else "t-" + digest("note", item["label"], item["note"].get("text", ""))
                    prev = notes.get(key)
                    if item["action"] == "deleted":
                        notes[key] = {**(prev or item), "action": "deleted"}
                    else:
                        notes[key] = item
        for key, item in notes.items():
            try:
                self.app_note(key, item)
            except Exception as e:
                log(f"app note skipped: {safe_error(e)}")
                self.count("app notes with errors")
        tally: dict[str, list[int]] = {}
        for (_, tip), vote in votes.items():
            t = tally.setdefault(tip, [0, 0])
            if vote == "up":
                t[0] += 1
            elif vote == "down":
                t[1] += 1
        for tip, (up, down) in tally.items():
            if down or ("tipvote", tip) in self.by_key:
                self.tip_issue(tip, up, down, info.get(tip, ("", "")))
        self.vote_summary(tally, info)

    def app_note(self, key, item):
        entry = self.by_key.get(("note", key))
        if item["action"] == "deleted":
            if entry and not entry["state"].get("deleted"):
                self.mark_deleted_note(entry)
            return
        note = item["note"]
        label = clean(item.get("label") or "")
        topic = note.get("topic") or ("verdict" if note.get("kind") == "why" else note.get("kind") or "tip")
        src = (note.get("source") or {}).get("url") or ""
        lines = [quote(clip(clean(note.get("text", "")), 4000)), "", f"**Matchup:** {label or 'unknown'}",
                 f"**Topic:** {clean(str(topic))}"]
        if src:
            lines.append(f"**Source:** <{clean(src)}>")
        if item.get("build"):
            lines.append(f"**Build:** {clean(item['build'])}")
        body = "\n".join(lines) + "\n\n---\nPosted from the app with \"Post to developer\" (1.3 and older)"
        title = clip(f"Tip from the app: {label or 'note'}", 200)
        h = digest(title, body)
        if entry is None:
            if not self.app_room():
                return
            st = {"src": "note", "key": key, "h": h}
            issue = self.g.create(title, f"{body}\n{marker(st)}", ["tip", FROM_APP])
            self.by_key[("note", key)] = {"issue": issue, "state": st}
            self.count("app notes created")
        elif entry["state"].get("h") != h and not entry["state"].get("deleted"):
            self.g.update(entry["issue"]["number"], title=title)
            self.save_state(entry, body, h=h)
            self.count("app notes updated")

    def app_room(self):
        """At most MAX_NEW_APP_ISSUES new issues from the webhook channel per run: anyone who digs the webhook address out
        of the app could post fake votes, and a flood should not fill the issue list. The rest follows in later runs."""
        if self.new_app_issues >= MAX_NEW_APP_ISSUES:
            self.count("app issues left for the next run")
            return False
        self.new_app_issues += 1
        return True

    def mark_deleted_note(self, entry):
        self.g.update(entry["issue"]["number"], title="Deleted by the tester", state="closed", state_reason="not_planned")
        self.save_state(entry, "Deleted by the tester in the app.", deleted=True)
        self.count("app notes deleted")

    def tip_issue(self, tip, up, down, info):
        label, excerpt = clean(info[0]), clean(info[1])
        title = clip(f"Disliked tip: {label or tip}", 200)
        body = (f"{quote(excerpt) if excerpt else '> (tip text not in the votes)'}\n\n**Matchup:** {label or 'unknown'}\n"
                f"**Votes:** {THUMBS} {up} · \U0001F44E {down} (the newest vote per tester)\n**Tip id:** `{tip}`\n\n---\n"
                "Likes and dislikes from the app")
        h = digest(title, body)
        entry = self.by_key.get(("tipvote", tip))
        if entry is None:
            if not self.app_room():
                return
            st = {"src": "tipvote", "key": tip, "h": h}
            issue = self.g.create(title, f"{body}\n{marker(st)}", [TIP_VOTE, FROM_APP])
            self.by_key[("tipvote", tip)] = {"issue": issue, "state": st}
            self.count("tip vote issues created")
        elif entry["state"].get("h") != h:
            self.g.update(entry["issue"]["number"], title=title)
            self.save_state(entry, body, h=h)
            self.count("tip vote issues updated")

    def vote_summary(self, tally, info):
        if not tally:
            return
        rows = sorted(tally.items(), key=lambda kv: (-kv[1][1], -kv[1][0], kv[0]))
        out = ["Every tip testers voted on in the app, most dislikes first. The newest vote per tester counts.", "",
               f"| Tip | Matchup | {THUMBS} | \U0001F44E |", "|---|---|---:|---:|"]
        for tip, (up, down) in rows[:300]:
            label, excerpt = info.get(tip, ("", ""))
            cell = lambda s: clean(s).replace("|", "/").replace("\n", " ")
            out.append(f"| {cell(clip(excerpt, 90)) or '`' + tip + '`'} | {cell(label)} | {up} | {down} |")
        if len(rows) > 300:
            out.append(f"\n{len(rows) - 300} more tips not listed.")
        body = "\n".join(out) + "\n\n---\nUpdated every hour from the app's votes"
        h = digest(body)
        entry = self.by_key.get(("summary", "tip-votes"))
        if entry is None:
            st = {"src": "summary", "key": "tip-votes", "h": h}
            issue = self.g.create("Tip votes", f"{body}\n{marker(st)}", [TIP_VOTE, FROM_APP])
            self.by_key[("summary", "tip-votes")] = {"issue": issue, "state": st}
            self.count("vote summary created")
        elif entry["state"].get("h") != h:
            self.save_state(entry, body, h=h)
            self.count("vote summary updated")

    def run(self):
        self.g.ensure_labels()
        self.load()
        log(f"issues known: {len(self.by_key)}")
        self.forum()
        if self.cfg.get("app_notes"):
            self.app()
        for k, v in sorted(self.counts.items()):
            log(f"{k}: {v}")
        if not self.counts:
            log("nothing new")


# ---------------------------------------------------------------- parsing the app's webhook messages

JSON_BLOCK = re.compile(r"```json\n(.*?)\n```", re.S)
TESTER = re.compile(r"tester ([0-9a-z]+)\)?\s*$")
OLD_VOTE = {"Tip liked": "up", "Tip disliked": "down", "Like taken back": "none", "Dislike taken back": "none"}


def _head_parts(head: str) -> list[str]:
    return [p.strip() for p in head.split(" \u00B7 ")]


def parse_app_message(content: str):
    """Yields ("vote", {tester, id, vote, label, excerpt}) and ("note", {tester, action, label, build, note}) items.
    Formats: app/src-tauri/src/votes.rs (batches since 1.4) and share.rs (notes; per-click votes before 1.4)."""
    if not content.startswith("**"):
        return
    head, _, rest = content.partition("\n")
    title = head[2: head.find("**", 2)] if head.find("**", 2) > 0 else ""
    tm = TESTER.search(head)
    tester = tm.group(1) if tm else "?"
    block = JSON_BLOCK.search(content)
    if title == "Tip votes" and block:
        try:
            data = json.loads(block.group(1))
        except ValueError:
            return
        if not isinstance(data, dict) or not isinstance(data.get("votes"), list):
            return
        lines = [l for l in rest[: rest.find("```json")].split("\n") if l.strip()]
        for i, v in enumerate(data.get("votes", [])):
            label = excerpt = ""
            if i < len(lines):
                m = re.match(r"^\S+(?: (?:like|dislike) taken back:)? (.*?) \u00B7 \"(.*)\"$", lines[i])
                if m:
                    label, excerpt = m.group(1), m.group(2)
            if isinstance(v, dict) and ID.match(str(v.get("id") or "")) and v.get("vote") in ("up", "down", "none"):
                yield "vote", {"tester": str(data.get("tester", tester)), "id": v["id"], "vote": v["vote"],
                               "label": label, "excerpt": excerpt}
        return
    word = re.sub(r"^\S+ ", "", title) if title and not title.startswith("Note") else title
    if word in OLD_VOTE:
        tip = re.search(r"\nTip id: (\S+)\s*$", content)
        if tip and ID.match(tip.group(1)):
            parts = _head_parts(head)
            excerpt = " ".join(l[2:] for l in rest.split("\n") if l.startswith("> "))
            yield "vote", {"tester": tester, "id": tip.group(1), "vote": OLD_VOTE[word],
                           "label": parts[1] if len(parts) > 1 else "", "excerpt": clip(excerpt, 160)}
        return
    if title.startswith("Note ") and (block or "\n(note JSON too long for one message)" in content):
        if block:
            try:
                note = json.loads(block.group(1))
            except ValueError:
                return
            if not isinstance(note, dict) or not isinstance(note.get("text", ""), str):
                return
            if not isinstance(note.get("source") or {}, dict):
                note = {**note, "source": None}
        else:  # a long note: share.rs leaves the JSON out, the text is still there as a quote (no id: matched by text)
            quoted = [l[2:] for l in rest.split("\n") if l.startswith("> ")]
            src = re.search(r"\nSource: <([^>\n]*)>", content)
            note = {"text": "\n".join(quoted), "source": {"url": src.group(1)} if src else None}
        parts = _head_parts(head)
        build = next((p[6:] for p in parts if p.startswith("build ")), "")
        action = title[5:]
        yield "note", {"tester": tester, "action": "posted" if action == "added" else action,
                       "label": parts[1] if len(parts) > 1 else "", "build": build, "note": note}


# ---------------------------------------------------------------- main

def main(argv):
    dry = "--dry-run" in argv
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "config.json"), encoding="utf-8") as f:
        cfg = json.load(f)
    dtoken, gtoken, repo = os.environ.get("DISCORD_BOT_TOKEN"), os.environ.get("GITHUB_TOKEN"), os.environ.get("GITHUB_REPOSITORY")
    if not (dtoken and gtoken and repo):
        log("DISCORD_BOT_TOKEN, GITHUB_TOKEN and GITHUB_REPOSITORY must be set")
        return 2
    dh = Http({"Authorization": f"Bot {dtoken.strip()}"})
    gh = Http({"Authorization": f"Bearer {gtoken.strip()}", "X-GitHub-Api-Version": "2022-11-28"})
    if dry:
        dh, gh = DryRun(dh), DryRun(gh)
    sync = Sync(Discord(dh), GitHub(gh, repo), cfg, f"https://github.com/{repo}/issues")
    try:
        sync.run()
    except Exception as e:  # no traceback: its message could quote feedback text, and the log is public
        log(f"stopped: {safe_error(e)}")
        return 1
    if dry:
        writes = dh.writes + gh.writes  # type: ignore[attr-defined]
        kinds = {}
        for w in writes:
            kinds[w] = kinds.get(w, 0) + 1
        log("dry run, writes not sent:", json.dumps(kinds, indent=1) if kinds else "none")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
