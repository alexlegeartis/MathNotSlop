#!/usr/bin/env python3
"""Summarize the two prize registries; avoid summing the overlapping cohorts."""
import collections
import json
from pathlib import Path

root = Path(__file__).resolve().parent

def load(name):
    with (root / name).open(encoding='utf-8') as stream:
        return [json.loads(line) for line in stream if line.strip()]

ppl = load('ppl-progress.jsonl')
direct = load('direct-prizes.jsonl')
evidence = load('prize-tag-evidence.jsonl')
assert len(ppl) == len({row['ppl_id'] for row in ppl})
assert len(direct) == len({row['question_key'] for row in direct})
summary = {
    'ppl': {
        'distinct_logged_ids': len(ppl),
        'ids_with_explicit_screen': sum(bool(row['explicit_screen_events']) for row in ppl),
        'distinct_ids_with_recorded_attempt': sum(bool(row['recorded_attempt_ids']) for row in ppl),
        'unique_recorded_attempt_ids': len({value for row in ppl for value in row['recorded_attempt_ids']}),
        'ids_with_prior_found': sum(row['prior_found'] for row in ppl),
    },
    'direct_reviewed_seed': {
        'count': len(direct),
        'math_status': dict(collections.Counter(row['mathematical_status'] for row in direct)),
        'availability': dict(collections.Counter(row['prize_availability'] for row in direct)),
        'awards_confirmed': sum(row['award_confirmed'] for row in direct),
        'payments_confirmed': sum(row['payment_confirmed'] for row in direct),
        'complete_coverage': False,
    },
    'retrospective_offer_evidence': {
        'observations': len(evidence),
        'event_associated_keys': len({row['question_key'] for row in evidence}),
        'not_a_deduplicated_prize_count': True,
    },
}
print(json.dumps(summary, ensure_ascii=False, indent=2))
