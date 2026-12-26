#!/usr/bin/env python3
"""Age-matched descriptive follow-up of prospectively screened source questions."""
import argparse
import collections
import datetime as dt
import json
from pathlib import Path

from summarize import BOUNDARY, canonical, instant, load_events, rate

ROOT = Path(__file__).resolve().parent
VERIFIED = {"verified_full_new", "published_full_new"}
INVALIDATED = {"retracted", "prior_solved", "verified_known"}

def eligible_screen(e):
    return (e["stage"] == "screen"
            and e.get("cohort_origin", "prospective") == "prospective"
            and e.get("duplicate_kind") != "internal_same_question")

def grouped_events(events, cutoff, aliases, overrides):
    result = collections.defaultdict(list)
    seen = set()
    for raw in sorted(events, key=lambda e: instant(e["timestamp_utc"])):
        if raw["event_id"] in seen:
            continue
        seen.add(raw["event_id"])
        e = {**raw, **overrides.get(raw["event_id"], {})}
        if (e.get("retrospective") or e["stage"] in {"switch", "coverage"}
                or not instant(BOUNDARY) <= instant(e["timestamp_utc"]) <= cutoff):
            continue
        result[canonical(e["question_key"], aliases)].append(e)
    return result

def event_interval(e):
    value = instant(e["timestamp_utc"])
    span = e.get("event_time_interval")
    if isinstance(span, dict) and span.get("not_before") and span.get("not_after"):
        return instant(span["not_before"]), instant(span["not_after"])
    return value, value

def endpoint(es, horizon):
    attempted = verified = published = False
    status = "not_attempted"
    for e in es:
        if instant(e["timestamp_utc"]) > horizon:
            continue
        o = e["outcome"]
        if e["stage"] == "attempt":
            attempted = True
        if o in VERIFIED:
            verified = True
        if o == "published_full_new":
            published = True
        if o in INVALIDATED:
            verified = published = False
        if o not in {"switched", "duplicate"}:
            status = o
    return attempted, verified, published, status

def window_summary(groups, cutoff, days, include_inferred=False):
    age = dt.timedelta(days=days)
    first_screens = {}
    for k, rows in groups.items():
        screens = [e for e in rows if eligible_screen(e)]
        if screens:
            first_screens[k] = screens[0]
    excluded_inferred = 0
    immature = 0
    uncertain = 0
    n = attempt = verify = pub = ver_attempt = prior = 0
    terminal = collections.Counter()
    # Timestamp convention is conservative about maturity: use the recorded
    # timestamp (upper bound for interval-recorded screens). Exclude ambiguous
    # within-window outcomes from the primary endpoint rather than impute them.
    for k, enrollment in first_screens.items():
        if enrollment.get("screen_inferred", False) and not include_inferred:
            excluded_inferred += 1
            continue
        start = instant(enrollment["timestamp_utc"])
        start_low, start_high = event_interval(enrollment)
        horizon = start + age
        if horizon > cutoff:
            immature += 1
            continue
        end_low, end_high = start_low + age, max(start_high, start) + age
        rows = groups[k]
        # A timestamped earlier candidate may be a carry-in; report this separately.
        if any(e["stage"] == "attempt" and instant(e["timestamp_utc"]) < start_low for e in rows):
            uncertain += 1
            continue
        if any(e["stage"] in {"attempt", "review", "publish", "correction"}
               and event_interval(e)[0] <= end_high
               and event_interval(e)[1] > end_low
               for e in rows):
            # An exact event at an exact deadline is included (not ambiguous).
            uncertain += 1
            continue
        a, v, p, final = endpoint(rows, horizon)
        n += 1
        attempt += a
        verify += v
        pub += p
        ver_attempt += v and a
        prior += final in {"prior_solved", "verified_known"}
        terminal[final] += 1
    return {
        "followup_days": days,
        "include_inferred_enrollment": include_inferred,
        "mature_questions_with_unambiguous_endpoint": n,
        "excluded_inferred_enrollment": excluded_inferred,
        "immature_questions": immature,
        "excluded_ambiguous_timing_or_pre_enrollment_attempt": uncertain,
        "attempted_by_deadline": attempt,
        "verified_full_new_by_deadline": verify,
        "published_full_new_by_deadline": pub,
        "prior_or_known_at_deadline": prior,
        "end_to_end_yield_at_deadline": rate(verify, n),
        "mathematical_success_among_attempted_by_deadline": rate(ver_attempt, attempt),
        "terminal_status_counts": dict(sorted(terminal.items())),
    }

def summarize_followup(events, cutoff, aliases=None, overrides=None, windows=(7,30)):
    cut = instant(cutoff)
    groups = grouped_events(events, cut, aliases or {}, overrides or {})
    return {
        "cohort_start_utc": BOUNDARY, "cutoff_utc": cutoff,
        "first_possible_maturity_utc": {str(days): (instant(BOUNDARY)+dt.timedelta(days=days)).isoformat() for days in windows},
        "primary_explicit_first_screen": [window_summary(groups, cut, days) for days in windows],
        "sensitivity_including_inferred_first_screen": [window_summary(groups, cut, days, True) for days in windows],
        "interpretation": "Recorded adaptively selected questions, not a benchmark pass rate. Outcomes are frozen at the age-matched deadline; later corrections belong to subsequent reports. Null ratios indicate no eligible denominator.",
    }

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--cutoff", default=dt.datetime.now(dt.timezone.utc).isoformat())
    parser.add_argument("--root", type=Path, default=ROOT)
    args = parser.parse_args()
    root = args.root
    aliases = json.loads((root/"question_aliases.json").read_text())
    p = root/"event_overrides.json"
    overrides = json.loads(p.read_text()) if p.exists() else {}
    print(json.dumps(summarize_followup(load_events(root), args.cutoff, aliases, overrides), indent=2))
