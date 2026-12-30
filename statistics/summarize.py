#!/usr/bin/env python3
"""Summarize prospectively logged discovery events; use only the standard library."""
import argparse
import collections
import datetime as dt
import json
import re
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

def summarize(events, cutoff, aliases=None, overrides=None):
    aliases = aliases or {}
    overrides = overrides or {}
    ids, by_question, attempts = set(), collections.defaultdict(list), set()
    outcomes = collections.Counter()
    switches, switch_kinds = set(), collections.Counter()
    switch_dispositions = collections.Counter()
    switch_joint = collections.Counter()
    raw_attempt_keys = set()
    invalid_switches = 0
    # Apply explicit adjudicated corrections before chronological validation.
    normalized = ({**e, **overrides.get(e["event_id"], {})} for e in events)
    for e in sorted(normalized, key=lambda x: instant(x["timestamp_utc"])):
        if e["retrospective"] or not instant(BOUNDARY) <= instant(e["timestamp_utc"]) <= instant(cutoff):
            continue
        if e["event_id"] in ids:
            continue
        ids.add(e["event_id"])
        outcomes[e["outcome"]] += 1
        if e["stage"] == "switch":
            origin, target = e.get("from_question_key"), e.get("to_question_key")
            if not origin or not target or canonical(origin, aliases) == canonical(target, aliases) or not e.get("switch_kind"):
                invalid_switches += 1
                continue
            receipt = (e["lane"], e["timestamp_utc"], canonical(origin, aliases),
                       canonical(target, aliases), e.get("attempt_id"), e["switch_kind"])
            if receipt not in switches:
                switches.add(receipt)
                switch_kinds[e["switch_kind"]] += 1
                switch_dispositions[e.get("disposition", "unknown")] += 1
                switch_joint[e["switch_kind"] + ":" + e.get("disposition", "unknown")] += 1
            continue
        if e["stage"] == "coverage":
            continue
        key = canonical(e["question_key"], aliases)
        by_question[key].append(e)
        if e["stage"] == "attempt":
            raw_attempt_keys.add(e["question_key"])
            if e.get("attempt_id"):
                attempts.add((key, e["attempt_id"]))
    # Cohort membership requires a first screening event. A review, publication,
    # or explicitly internal duplicate alone may be a historical carry-in.
    screened = {k for k, es in by_question.items() if any(e["stage"] == "screen" and e.get("duplicate_kind") != "internal_same_question" and e.get("cohort_origin", "prospective") == "prospective" for e in es)}
    attempted = {k for k in screened if any(e["stage"] == "attempt" for e in by_question[k])}
    carry_in = set(by_question) - screened
    inferred_only = {k for k in screened if not any(e["stage"] == "screen" and
                     not e.get("screen_inferred", False) and
                     e.get("duplicate_kind") != "internal_same_question" and
                     e.get("cohort_origin", "prospective") == "prospective" for e in by_question[k])}
    scientific = {}
    live_links = {}
    verified, published, terminal = set(), set(), {}
    for k in screened:
        es = by_question[k]
        for e in es:
            if e.get("chronology_annotation_only"):
                continue
            o = e["outcome"]
            if o in {"verified_full_new", "published_full_new"}:
                verified.add(k)
                scientific[k] = "published_full_new" if k in published or o == "published_full_new" else "verified_full_new"
            if o == "published_full_new":
                published.add(k)
                live_links[k] = e.get("publication_url") or e.get("note_path") or None
            if e.get("novelty_status") == "prior_claim_pending":
                # Earlier same-scope claim has not been verified. Preserve the proof
                # receipt, but exclude the question from unqualified novelty counts.
                verified.discard(k)
                published.discard(k)
                scientific[k] = "prior_claim_pending"
                live_links.pop(k, None)
            if o in {"retracted", "prior_solved", "verified_known"}:
                verified.discard(k)
                published.discard(k)
                scientific[k] = o
                live_links.pop(k, None)
            if o not in {"switched", "duplicate"} or k not in terminal:
                terminal[k] = o
    final_counts = collections.Counter(terminal.values())
    def link_key(value):
        if not value:
            return None
        match = re.search(r"/notes/([^/?#]+)", value)
        if match:
            return match.group(1)
        value = value.rstrip("/")
        if value.endswith("/note.pdf") or value.endswith("/README.md"):
            value = value.rsplit("/", 1)[0]
        return value.rsplit("/", 1)[-1]
    notes = collections.Counter(link_key(v) for k,v in live_links.items() if k in published and v)
    linked = sum(notes.values())
    remaining = collections.Counter()
    duplicate_kinds = collections.Counter()
    prior_art_stages = collections.Counter()
    for key in screened:
        es = by_question[key]
        statuses = [e["open_status"] for e in es if e.get("open_status") and e["outcome"] != "duplicate" and not e.get("chronology_annotation_only")]
        state = statuses[-1] if statuses else "unverified"
        for e in es:
            if e.get("duplicate_kind") not in (None, "none", "unknown"):
                duplicate_kinds[e["duplicate_kind"]] += 1
            if not e.get("chronology_annotation_only") and e.get("prior_art_found_stage") not in (None, "not_found", "unknown"):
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
    # Report actual logged chronology separately from later metadata-only receipts.
    # The complete ledger includes historical carry-ins; the strict screened cohort
    # above is retained for comparable discovery-yield statistics.
    stage_relation = collections.defaultdict(lambda: {"events": 0, "keys": set(),
                                                      "earlier_candidate_keys": set()})
    annotation_counts = collections.Counter()
    valid_stages = {"before_attempt", "during_attempt", "after_candidate", "after_publication", "unknown"}
    for key, es in by_question.items():
        for e in es:
            stage = e.get("prior_art_found_stage")
            if e.get("chronology_annotation_only"):
                annotation_counts[stage if stage in valid_stages else "unknown"] += 1
                continue
            relation = e.get("duplicate_kind")
            if stage not in valid_stages and relation not in {"external_prior_solution", "internal_same_question"}:
                continue
            stage = stage if stage in valid_stages else "unknown"
            relation = relation if relation in {"external_prior_solution", "internal_same_question"} else "untyped"
            bucket = stage_relation[(stage, relation)]
            bucket["events"] += 1
            bucket["keys"].add(key)
            aid = e.get("attempt_id")
            if stage == "after_candidate" and aid and any(
                x.get("attempt_id") == aid and x.get("outcome") in {"candidate", "verified_full_new", "published_full_new"}
                and x["stage"] in {"attempt", "correction", "review", "publish"}
                and not x.get("chronology_annotation_only")
                and not x.get("timestamp_is_interval_upper_bound")
                and instant(x["timestamp_utc"]) < instant(e["timestamp_utc"])
                for x in es):
                bucket["earlier_candidate_keys"].add(key)
    chronology = {stage + ":" + relation: {
        "events": v["events"], "distinct_question_keys": len(v["keys"]),
        "distinct_keys_with_separately_timestamped_candidate_same_attempt": len(v["earlier_candidate_keys"])
        } for (stage, relation), v in sorted(stage_relation.items())}
    resolved = {"verified_full_new", "published_full_new", "published_other", "prior_solved", "duplicate", "rejected", "verified_known", "abandoned", "retracted"}
    return {
        "cohort_start_utc": BOUNDARY, "cutoff_utc": cutoff,
        "distinct_screened_questions": len(screened),
        "distinct_attempted_questions": len(attempted),
        "screened_with_inferred_screen_only": len(inferred_only),
        "raw_distinct_attempt_keys_before_cohort_gate": len(raw_attempt_keys),
        "canonical_distinct_attempt_keys_before_cohort_gate": len({k for k,es in by_question.items() if any(e["stage"] == "attempt" for e in es)}),
        "logged_distinct_switch_receipts": len(switches),
        "switch_kind_counts": dict(sorted(switch_kinds.items())),
        "switch_disposition_counts": dict(sorted(switch_dispositions.items())),
        "switch_kind_disposition_counts": dict(sorted(switch_joint.items())),
        "invalid_or_same_question_switch_receipts": invalid_switches,
        "documented_attempt_ids": sum(k in screened for k, aid in attempts),
        "carry_in_or_missing_screen_questions": len(carry_in),
        "attempt_events_without_id": sum(e["stage"] == "attempt" and not e.get("attempt_id") for es in by_question.values() for e in es),
        "verified_full_new_questions": len(verified),
        "published_full_new_questions": len(published),
        "published_full_new_with_recorded_attempt": len(published & attempted),
        "verified_full_new_with_recorded_attempt": len(verified & attempted),
        "published_full_new_with_inferred_screen_only": len(published & inferred_only),
        "linked_published_questions": linked,
        "published_questions_missing_note_link": len(published) - linked,
        "distinct_linked_note_slugs": len(notes),
        "questions_per_linked_note_histogram": dict(sorted(collections.Counter(notes.values()).items())),
        "current_scientific_status_counts": dict(sorted(collections.Counter(scientific.values()).items())),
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
        "all_logged_prior_stage_relation_counts": chronology,
        "prior_chronology_annotation_counts_separate": dict(sorted(annotation_counts.items())),
        "prior_chronology_warning": "Raw reported stage, not inferred order; metadata-only chronological clarifications are separate and do not inflate prior events. Earlier candidate evidence requires a separate earlier timestamp for the same attempt. Historical missing entries remain unknown; these counts do not measure published duplicates.",
        "coverage_warning": "Counts reflect recorded events only; missing logs are not zero attempts or switches. Inferred screens, carry-in and explicit switch coverage are reported separately."
    }

def load_events(root=ROOT):
    """Read the legacy append-only prefix and numeric continuation shards."""
    root = Path(root)
    paths = [root / "events.jsonl", *sorted((root / "events.d").glob("*.jsonl"))]
    for path in paths:
        with path.open(encoding="utf-8") as stream:
            for line in stream:
                if line.strip():
                    yield json.loads(line)

if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--cutoff", default=dt.datetime.now(dt.timezone.utc).isoformat())
    args = p.parse_args()
    rows = list(load_events())
    aliases = json.loads((ROOT / "question_aliases.json").read_text())
    override_path = ROOT / "event_overrides.json"
    overrides = json.loads(override_path.read_text()) if override_path.exists() else {}
    print(json.dumps(summarize(rows, args.cutoff, aliases, overrides), indent=2))
