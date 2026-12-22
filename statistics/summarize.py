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

def canonical(key, aliases):
    seen = set()
    while key in aliases:
        if key in seen:
            raise ValueError("Cycle in question aliases: " + key)
        seen.add(key)
        key = aliases[key]
    return key

def summarize(events, cutoff, aliases=None):
    aliases = aliases or {}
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
        key = canonical(e["question_key"], aliases)
        by_question[key].append(e)
        if e["stage"] == "attempt" and e.get("attempt_id"):
            attempts.add((key, e["attempt_id"]))
    # Cohort membership requires a first screening event. A review, publication,
    # or explicitly internal duplicate alone may be a historical carry-in.
    screened = {k for k, es in by_question.items() if any(e["stage"] == "screen" and e.get("duplicate_kind") != "internal_same_question" and e.get("cohort_origin", "prospective") == "prospective" for e in es)}
    attempted = {k for k in screened if any(e["stage"] == "attempt" for e in by_question[k])}
    carry_in = set(by_question) - screened
    verified, published, terminal = set(), set(), {}
    for k in screened:
        es = by_question[k]
        for e in es:
            o = e["outcome"]
            if o in {"verified_full_new", "published_full_new"}:
                verified.add(k)
            if o == "published_full_new":
                published.add(k)
            if o in {"retracted", "prior_solved", "verified_known"}:
                verified.discard(k)
                published.discard(k)
            if o not in {"switched", "duplicate"} or k not in terminal:
                terminal[k] = o
    final_counts = collections.Counter(terminal.values())
    remaining = collections.Counter()
    duplicate_kinds = collections.Counter()
    prior_art_stages = collections.Counter()
    for key in screened:
        es = by_question[key]
        statuses = [e["open_status"] for e in es if e.get("open_status") and e["outcome"] != "duplicate"]
        state = statuses[-1] if statuses else "unverified"
        for e in es:
            if e.get("duplicate_kind") not in (None, "none", "unknown"):
                duplicate_kinds[e["duplicate_kind"]] += 1
            if e.get("prior_art_found_stage") not in (None, "not_found", "unknown"):
                prior_art_stages[e["prior_art_found_stage"]] += 1
        if key in verified or terminal.get(key) in {"prior_solved", "verified_known"} or state == "known_solved":
            continue
        if state != "verified_open_at_screen":
            remaining["unknown_or_disputed_open_status"] += 1
        elif terminal.get(key) == "candidate":
            remaining["pending_candidate_review"] += 1
        elif terminal.get(key) in {"partial", "conditional", "published_other"}:
            remaining["partial_or_conditional_only"] += 1
        elif key in attempted:
            remaining["attempted_but_unresolved"] += 1
        else:
            remaining["not_attempted"] += 1
    resolved = {"verified_full_new", "published_full_new", "published_other", "prior_solved", "duplicate", "rejected", "verified_known", "abandoned", "retracted"}
    return {
        "cohort_start_utc": BOUNDARY, "cutoff_utc": cutoff,
        "distinct_screened_questions": len(screened),
        "distinct_attempted_questions": len(attempted),
        "documented_attempt_ids": sum(k in screened for k, aid in attempts),
        "carry_in_or_missing_screen_questions": len(carry_in),
        "attempt_events_without_id": sum(e["stage"] == "attempt" and not e.get("attempt_id") for es in by_question.values() for e in es),
        "verified_full_new_questions": len(verified),
        "published_full_new_questions": len(published),
        "end_to_end_yield": rate(len(verified), len(screened)),
        "mathematical_success_rate": rate(len(verified & attempted), len(attempted)),
        "unresolved_questions": sum(k not in verified and terminal.get(k) not in {"prior_solved", "verified_known"} for k in screened),
        "workflow_closed_or_abandoned_questions": sum(terminal.get(k) in resolved for k in screened),
        "latest_outcome_counts": dict(sorted(final_counts.items())),
        "event_outcome_counts": dict(sorted(outcomes.items())),
        "verified_open_questions_left_to_solve": sum(n for k,n in remaining.items() if k != "unknown_or_disputed_open_status"),
        "remaining_question_breakdown": dict(sorted(remaining.items())),
        "duplicate_kind_event_counts": dict(sorted(duplicate_kinds.items())),
        "prior_art_discovery_stage_event_counts": dict(sorted(prior_art_stages.items())),
        "coverage_warning": "Counts reflect recorded events only; missing logs are not zero attempts."
    }

if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--cutoff", default=dt.datetime.now(dt.timezone.utc).isoformat())
    args = p.parse_args()
    rows = [json.loads(line) for line in (ROOT / "events.jsonl").read_text().splitlines() if line.strip()]
    aliases = json.loads((ROOT / "question_aliases.json").read_text())
    print(json.dumps(summarize(rows, args.cutoff, aliases), indent=2))
