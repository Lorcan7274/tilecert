#!/usr/bin/env python3
"""Sync live GitHub PR/issue statuses in docs/UPSTREAM_CONTRIBUTIONS.md."""

from __future__ import annotations

import datetime as dt
import json
import os
import re
import subprocess
import sys
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_DOC = ROOT / "docs" / "UPSTREAM_CONTRIBUTIONS.md"

ROW_RE = re.compile(
    r"^\|\s*`([^`]+)`\s*\|\s*\[#(\d+)\]\("
    r"(https://github\.com/([^/]+)/([^/]+)/(pull|issues)/(\d+))"
    r"\)\s*\|\s*([^|]+?)\s*\|\s*(.*?)\s*\|$"
)

STATUS_ORDER = {
    "Merged": 0,
    "Merged (`dev`)": 0,
    "Approved": 1,
    "Open": 2,
    "Closed": 3,
    "Open (issue)": 4,
    "Closed (issue)": 5,
}


def get_token() -> str:
    for env in ("GITHUB_TOKEN", "GH_TOKEN"):
        tok = os.environ.get(env, "").strip()
        if tok:
            return tok
    try:
        tok = subprocess.check_output(["gh", "auth", "token"], text=True).strip()
        if tok:
            return tok
    except (FileNotFoundError, subprocess.CalledProcessError):
        pass
    raise SystemExit("ERROR: set GITHUB_TOKEN / GH_TOKEN or authenticate with `gh auth login`")


def graphql_query(token: str, query: str) -> dict:
    req = urllib.request.Request(
        "https://api.github.com/graphql",
        data=json.dumps({"query": query}).encode("utf-8"),
        headers={
            "Authorization": f"Bearer {token}",
            "Content-Type": "application/json",
            "User-Agent": "tilecert-upstream-sync",
        },
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        payload = json.loads(resp.read().decode("utf-8"))
    if payload.get("errors"):
        raise RuntimeError(f"GraphQL errors: {payload['errors']}")
    return payload["data"]


def classify_pr(pr: dict) -> str:
    if pr["merged"]:
        return "Merged"
    if pr["state"] == "CLOSED":
        # Copybara / Phabricator / Sapling land PRs directly via commit and close the GitHub PR.
        events = (pr.get("timelineItems") or {}).get("nodes") or []
        for ev in events:
            closer = (ev or {}).get("closer") or {}
            if closer.get("__typename") == "Commit":
                return "Merged"
        return "Closed"
    decision = pr.get("reviewDecision")
    if decision == "APPROVED":
        return "Approved"
    if decision != "CHANGES_REQUESTED":
        reviews = (pr.get("latestOpinionatedReviews") or {}).get("nodes") or []
        states = {r.get("state") for r in reviews if r}
        if "APPROVED" in states and "CHANGES_REQUESTED" not in states:
            return "Approved"
    return "Open"


def fetch_statuses(token: str, items: list[tuple[str, str, str, int]]) -> list[str]:
    results: list[str] = []
    chunk_size = 40
    for start in range(0, len(items), chunk_size):
        chunk = items[start : start + chunk_size]
        parts = []
        for idx, (owner, repo, kind, num) in enumerate(chunk):
            if kind == "pull":
                parts.append(
                    f'p{idx}: repository(owner: "{owner}", name: "{repo}") '
                    f"{{ pullRequest(number: {num}) {{ state merged reviewDecision "
                    f"latestOpinionatedReviews(last: 20) {{ nodes {{ state }} }} "
                    f"timelineItems(last: 5, itemTypes: [CLOSED_EVENT]) {{ "
                    f"nodes {{ ... on ClosedEvent {{ closer {{ __typename }} }} }} }} }} }}"
                )
            else:
                parts.append(
                    f'p{idx}: repository(owner: "{owner}", name: "{repo}") '
                    f"{{ issue(number: {num}) {{ state }} }}"
                )
        data = graphql_query(token, "query { " + " ".join(parts) + " }")
        for idx, (_, _, kind, _) in enumerate(chunk):
            node = data[f"p{idx}"]
            if kind == "pull":
                results.append(classify_pr(node["pullRequest"]))
            else:
                state = node["issue"]["state"]
                results.append("Closed (issue)" if state == "CLOSED" else "Open (issue)")
    return results


def sync_file(path: Path) -> bool:
    original = path.read_text(encoding="utf-8")
    lines = original.splitlines()

    parsed_rows = []
    table_start = None
    table_end = None
    for i, line in enumerate(lines):
        m = ROW_RE.match(line)
        if m:
            if table_start is None:
                table_start = i
            table_end = i + 1
            parsed_rows.append(
                {
                    "idx": len(parsed_rows),
                    "repo_label": m.group(1),
                    "num_str": m.group(2),
                    "url": m.group(3),
                    "owner": m.group(4),
                    "repo": m.group(5),
                    "kind": m.group(6),
                    "num": int(m.group(7)),
                    "status": m.group(8).strip(),
                    "desc": m.group(9).strip(),
                }
            )

    if not parsed_rows or table_start is None or table_end is None:
        raise RuntimeError(f"No contribution table rows found in {path}")

    token = get_token()
    live_statuses = fetch_statuses(
        token,
        [(r["owner"], r["repo"], r["kind"], r["num"]) for r in parsed_rows],
    )

    changed = False
    for row, live in zip(parsed_rows, live_statuses):
        # Preserve manual branch-merge annotations like `Merged (`dev`)` until PR merges to main.
        if row["status"].startswith("Merged (") and live in ("Open", "Approved"):
            continue
        if row["status"] != live:
            print(f"Updated {row['owner']}/{row['repo']}#{row['num']}: {row['status']} -> {live}")
            row["status"] = live
            changed = True

    sorted_rows = sorted(
        parsed_rows,
        key=lambda r: (STATUS_ORDER.get(r["status"], 99), r["idx"]),
    )
    new_table_lines = [
        f"| `{r['repo_label']}` | [#{r['num_str']}]({r['url']}) | {r['status']} | {r['desc']} |"
        for r in sorted_rows
    ]
    if new_table_lines != lines[table_start:table_end]:
        changed = True

    if not changed:
        print("No status changes.")
        return False

    new_lines = lines[:table_start] + new_table_lines + lines[table_end:]
    today = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d")
    updated = "\n".join(new_lines) + "\n"
    updated = re.sub(
        r"Status is current as of \d{4}-\d{2}-\d{2}\.",
        f"Status is current as of {today}.",
        updated,
        count=1,
    )
    path.write_text(updated, encoding="utf-8")
    return True


def main() -> int:
    doc = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_DOC
    sync_file(doc)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
