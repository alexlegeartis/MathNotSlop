# Prize-task progress (separate cohort)

This directory separates documented monetary or nonmonetary prize questions from the ordinary SLOP discovery cohort. A prize announcement is not an entitlement to payment. AI eligibility, original mathematical scope, priority, sponsor adjudication, and payment are separate facts.

## Files

- `ppl-progress.jsonl`: deduplicated numerical IDs explicitly associated with Prize Problem Ledger in the prospective discovery events. An ID is counted only if an actual event names it; catalogue membership alone does not establish an active award. Multiple aliases and repeated attempts are grouped by numeric ID. Compound records lacking a unique ID are not assigned automatically.
- `direct-prizes.jsonl`: reviewed seed registry of prize-linked notes and one open candidate, sourced directly from articles, theses, challenge pages, or original announcements. This list is incomplete; absence is unknown, not evidence that a question was non-prize. Separate overlapping clauses count only if independently offered a prize.
- `summary.json`: snapshot counts with explicit denominators and cutoff. No estimated counts for unrecorded attempts. A full literal or related mathematical result is not automatically an eligible prize claim.

The initial PPL subset is reconstructed from the public event log through `statistics/events.d/000069.jsonl` (2026-12-27 06:52 UTC). It contains explicit screenings, attempts, or corrections. An attempted problem requires a non-inferred attempt ID. Earlier solutions are counted if a logged event has outcome `prior_solved`, irrespective of when discovered. These are descriptive statistics for logged IDs, not an estimate of success on all current awards.

The initial directly documented registry is a reviewed seed at 2026-12-27 07:32 UTC. Its Lean statuses distinguish checked finite counterexamples, verified theorems, pending formalization, and work not requested. We do not disclose correspondence or infer award adjudication from a paper, preprint, website posting, or proof-checker result. No award or payment is counted absent confirmation. Prize totals are not added across currencies.

Going forward, each documented prize task is tagged at screening with amount, currency/noncash, primary announcement link, award status (`active_verified`, `historical_unconfirmed`, `expired`, `withdrawn`, `already_awarded`, `ineligible`, or `unknown`), and eligibility/scope. Record attempts separately from paper publication, formal verification, adjudication, and payment. Do not equate tasks performed by prize-focused agents with prize tasks. Historical logs are not rewritten; corrections are append-only and evidence-linked.

`prize-tag-evidence.jsonl` is an additional retrospective index of documented-offer evidence matched to public event IDs. It includes multiple historical observations, source qualifications, aliases and provisional statuses. It is not a deduplicated prize catalogue and is excluded from the headline denominator until individual source and alias checks are complete. Unmatched records are not silently dropped into the verified cohort. `confirmed_payment`/`payment_confirmed` means payment to the SLOP project's claimant is confirmed, not whether an earlier external solver was paid.
