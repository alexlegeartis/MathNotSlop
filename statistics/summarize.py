#!/usr/bin/env python3
"""Summarize prospectively logged discovery events; use only the standard library."""
import argparse
import collections
import datetime as dt
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BASE = json.loads((ROOT / "baseline.json").read_text())
BOUNDARY = BASE["cohort_start_utc"]

def instant(s):
    return dt.datetime.fromisoformat(s.replace("Z", "+00:00"))

def rate(n, d):
    return n / d if d else None

def summarize(events, cutoff):
    ids, by_question, attempts = set(), collections.defaultdict(list), set()
    outcomes = collections.Counter()
    for e in sorted(events, key=lambda x: instant(x["timestamp_utc"])):
        if e["retrospective"] or not instant(BOUNDARY) <= instant(e["timestamp_utc"]) <= instant(cutoff):
            continue
        if e["event_id"] in ids:
            continue
        ids.add(e["event_id"])
        outcomes[e["outcome"]] += 1
        if e["stage"] == "coverage":
            continue
        by_question[e["question_key"]].append(e)
        if e["stage"] == "attempt" and e.get("attempt_id"):
            attempts.add((e["question_key"], e["attempt_id"]))
    screened = set(by_question)
    attempted = {k for k, es in by_question.items() if any(e["stage"] == "attempt" for e in es)}
    verified, published, terminal = set(), set(), {}
    for k, es in by_question.items():
        for e in es:
            o = e["outcome"]
            if o in {"verified_full_new", "published_full_new"}:
                verified.add(k)
            if o == "published_full_new":
                published.add(k)
            if o in {"retracted", "prior_solved", "verified_known", "duplicate"}:
                verified.discard(k)
                published.discard(k)
            if o not in {"switched"}:
                terminal[k] = o
    final_counts = collections.Counter(terminal.values())
    resolved = {"verified_full_new", "published_full_new", "published_other", "prior_solved", "duplicate", "rejected", "verified_known", "abandoned", "retracted"}
    return {
        "cohort_start_utc": BOUNDARY, "cutoff_utc": cutoff,
        "distinct_screened_questions": len(screened),
        "distinct_attempted_questions": len(attempted),
        "documented_attempt_ids": len(attempts),
        "attempt_events_without_id": sum(e["stage"] == "attempt" and not e.get("attempt_id") for es in by_question.values() for e in es),
        "verified_full_new_questions": len(verified),
        "published_full_new_questions": len(published),
        "end_to_end_yield": rate(len(verified), len(screened)),
        "mathematical_success_rate": rate(len(verified & attempted), len(attempted)),
        "unresolved_questions": sum(terminal.get(k) not in resolved for k in screened),
        "latest_outcome_counts": dict(sorted(final_counts.items())),
        "event_outcome_counts": dict(sorted(outcomes.items())),
        "coverage_warning": "Counts reflect recorded events only; missing logs are not zero attempts."
    }

if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--cutoff", default=dt.datetime.now(dt.timezone.utc).isoformat())
    args = p.parse_args()
    rows = [json.loads(line) for line in (ROOT / "events.jsonl").read_text().splitlines() if line.strip()]
    print(json.dumps(summarize(rows, args.cutoff), indent=2))
