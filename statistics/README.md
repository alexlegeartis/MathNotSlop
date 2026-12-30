# AI-led mathematical discovery: research statistics

This directory records the discovery process, including unsuccessful work. The initial historical corpus contains 630 note cards at the pinned baseline in `baseline.json`. These cards are not necessarily 630 distinct, newly solved questions. Historical screening and attempt denominators were not recorded exhaustively; do not infer a historical success rate from the corpus count.

## Literature coverage

See [citation statistics](citations/README.md) for the deduplicated author-name and referenced-work counts, reuse across notes, and reproducible snapshot history. These are literature-coverage measurements, not counts of citations received or successful discoveries.

## Prospective cohort

The logging boundary is 2026-12-22 21:18 UTC (23 December, 00:18 Moscow time). Record each distinct original mathematical question considered from this point forward, even if it is rejected before substantial proof work. A question already considered before the boundary belongs to the historical cohort, not a new problem selected prospectively. Retrospective events are kept separately and never used to estimate the prospective rate.

- **Question:** a canonical primary-source formulation (author, year, exact problem number, or stable link). Distinct parts of a question count separately only if independently stated in the source.
- **Screen:** check the precise source, status in the literature and catalogue, and whether the full question is tractable. Log rejected questions too.
- **Attempt:** a substantive proof or counterexample search, not merely a literature lookup. Different methods on one question are different attempts, never new questions. Give each attempt an ID.
- **Review:** check scope, mathematical correctness, prior literature, and any automated certificate. An AI review is not equivalent to formal verification or human peer review.
- **Publication:** attach the note path and commit. Multiple revisions and companion notes do not count as additional solved questions.
- **Switch:** when work changes from one question to another, log the reason; the next question receives its own ID.

Only a complete solution of the original question, independently checked for mathematical correctness and screened for priority, counts as a verified full new solution. "No earlier proof found" is a literature-screening outcome, not certainty of priority. Conditional results, restricted cases, reproductions, and repairs are reported separately. If subsequent checking uncovers prior work or an error, append a correction/retraction event; never erase the earlier event. If a scheduled run fails to execute or a log is incomplete, record coverage gaps instead of imputing failures.

## Files

- `baseline.json`: immutable historical snapshot and cohort boundary.
- `events.jsonl`: original append-only prospective event prefix, frozen when it reached the file-transport size limit (16,196 rows). The existing records have not been rewritten.
- `events.d/000001.jsonl` and subsequent zero-padded numbered `.jsonl` files: append-only continuation of the same normalized ledger. Read the prefix followed by these shards, in numeric filename order. No duplicate event IDs are introduced by sharding; raw working records are not published.
- `retrospective.jsonl`: explicitly incomplete historical reconstruction.
- `event.schema.json`: normalized event specification.
- `summarize.py`: reproducible counts and ratios, excluding retrospective entries.
- `significance.py`: daily current-rating distributions by displayed note date, and separately by first observed prospective verified full publication of each canonical question where the note is linked to the supplied catalogue snapshot. Run `python statistics/significance.py /path/to/catalogue.json` against a matching source snapshot. Missing publication links, undated entries and rating calibration are explicit limitations; do not infer compute-hour productivity from incomplete timing logs.

Events use UTC timestamps and pseudonymous research lanes. Do not copy private chats, hidden instructions, raw working notes, credentials, or personal account data. Only bibliographic identifiers, concise mathematical outcomes, non-sensitive reasons and public note references enter the public dataset.

## Reporting

At a fixed cutoff report: number of distinct questions screened; rejected as already solved or duplicate; number substantively attempted; attempts and switches; verified full novel candidates; published full novel questions; conditional/partial results; failed proofs, late prior-art discoveries, corrections, unresolved and abandoned questions. Report both end-to-end yield (verified full questions / distinct screened questions) and mathematical success rate (verified full questions / distinct attempted questions) with denominators. Show the unresolved count and follow-up window. Distinguish events, attempts, questions, and note cards. Report counts for the historical corpus separately.

The comparison is descriptive of an adaptively selected research process. It is not a pass@k or benchmark success rate on a fixed random sample of all open mathematics.

### Initial retrospective import

The first reconstruction contains 92 distinct question keys from one topology/analysis research lane, based on accessible historical records. Of these, 35 were abandoned, 21 were found already solved, 33 had a checked candidate (not necessarily full or novel), 2 were reported published, and 1 was awaiting independent audit. These classifications are historical lane reports, not a random sample or a project-wide success rate. With no verified full-question crosswalk yet, candidate and publication entries are conservatively not counted as new solved questions. Historical dates have day precision; UTC event timestamps mark reconstruction, not original discovery time.

## Deduplication and the remaining questions

The unit of scientific contribution is an original question, not a title, file, theorem statement, or agent run. Start with the repository's existing `note-aliases.json`, `result-families.json`, `result-types.json`, and `result-scopes.json`. These are useful evidence for a crosswalk, but a family is not automatically one mathematical question. Some notes answer multiple independently stated questions, while separate notes may settle different cases of the same question. Record the canonical source and exact statement first; merge keys in `question_aliases.json` only after a mathematical equivalence check. Do not merge simply because wording, authors, or keywords overlap.

Before starting a substantive attempt, search the existing catalogue and attempt ledger for the exact question, its aliases and related formulations. Check the original paper and independent literature for prior solutions. Preserve duplicate and overlap events; a repeat attack on a known in-house question is not a new question. Distinguish an internal duplicate (same original question), an internal overlap (different scope), an earlier external solution, and a related but distinct external theorem. Record when prior art was found (before work, during it, after candidate, or after publication), with its citation. Repetitions deliberately requested for independent review are review events, not fresh discovery attempts.

Report **left to solve** only over the finite screened set, not the universe of open mathematical questions. Among questions with verified open status at screening and no full solution yet, distinguish (a) not attempted, (b) attempted but incomplete/abandoned, (c) pending review of a full candidate, and (d) partial or conditional only. A question already solved externally is excluded; unknown/disputed status is a separate bin. Abandoning a problem ends an attempt, not the problem's mathematical status. A prior claim of solution later retracted returns to the appropriate unresolved bin. A restricted result is not a full resolution. The fraction remaining depends on screening choices and is not an estimate of all unsolved mathematics.

Baseline metadata at 630 live cards: 641 result-type records, 3 note alias records, 3 result families and 12 family-member links. The original source catalogue and these metadata are pinned in `baseline.json`; exact question deduplication remains an audit task. No historical or prospective denominator is inferred from card counts.

For an economical event log, keep the mandatory fields compact. Useful optional fields are approximate actual elapsed time, verified model/effort, resolution basis, scope, duplicate relationship, prior-art stage and proof-validation method. Leave unavailable fields null rather than estimating token use or active compute from calendar time. Reuse an attempt ID across incremental developments and log the conclusion only when material status changes. Publish normalized logs in batches with mathematical releases.

## Cross-check with Left to Solve

Use the [Left to Solve catalogue](https://huggingface.co/datasets/Left-To-Solve/open-problems), its [Lean proofs](https://huggingface.co/datasets/Left-To-Solve/lean-proofs), [live proof and review status](https://lefttosolve.com/solved), and [research data](https://lefttosolve.com/research). Check at intake and pre-publication. The downloadable snapshot as of 2026-12-12 is pinned at `3211839da681b6e2eb741bb15065194e640d95f4`; it is not the current live database. Match exact source URLs/IDs (Erdős number, MO/MSE question number, OEIS ID, paper and problem number), then candidate title/semantic matches. Human or mathematical review is required for statement equivalence, proof scope and chronology. A Lean proof of an incorrect or weaker statement is not a solution of the original question. Pending exact matches should be marked prior-art risk until checked, not claimed new. An earlier equivalent result counts as external prior work even if the new proof is written independently; credit the earlier result and distinguish an alternative proof from a first solution. A newer formalization of an earlier SLOP proof is not evidence that SLOP was preceded. Compare dates of publicly accessible evidence, not merely last modification dates.

Start a separate `external-crosswalk.jsonl` for historical candidate matches, including note slug, original source, external ID/URL, exact/stronger/weaker/overlap/unknown, proof date/PR, statement-review status, local evidence date, chronology verdict, and action. Never label an unreviewed title match a duplicate. Example: the 2026-12-08 Lean result for Klyachko's fixed-face-area realization question (https://lefttosolve.com/p/mo-148787, PR https://github.com/lefttosolve2/open-math-agents/pull/195048) preceded our unpublished candidate; the formal statement remains under review. Treat as a prior-art risk and exclude from novel published counts.

Cohort membership requires a first prospective screening event. Publication-only carry-ins and repeat encounters with historical questions do not enter the prospective denominator. Report unknown screens and carry-ins separately. For mature success-rate comparisons also use fixed follow-up windows (e.g. 7 and 30 days), and report an as-of backlog separately rather than counting all recently selected questions as failures.

Initial automated retrieval: [`lts-screening-summary.json`](lts-screening-summary.json), [`lts-candidates.tsv`](lts-candidates.tsv). Every row in the TSV is an unreviewed candidate, including source matches with different problem numbers and fuzzy title false positives. Reproduce with `python lts_match.py README.md open-problems.parquet output` (requires pyarrow and scikit-learn); the exact dataset checksum and pinned source are in the summary. Reviewed cases are kept separately in `external-crosswalk.jsonl`.

### Expanded historical reconstruction

The second import contains 335 distinct reported question keys from three research lanes (92 topology/analysis, 89 geometry, 154 probability). It is incomplete and intentionally keeps reported statuses without inferring novelty or completeness; 166 were reported published, 60 abandoned, 49 found already solved, and the remaining 60 had other recorded candidate, partial or unresolved statuses. Cross-lane semantic deduplication remains necessary. The first prospective import retains original event timestamps where available. Enrollment inferred from a contemporaneously logged first attempt is marked `screen_inferred`; unknown exact selection times are not invented. A single referee report on two independently stated conjectures is split by those two canonical questions, not counted as a third question. The first cohort is still immature; no project-wide success probability is inferred.

### Explicit question transitions (from 24 December 2026, 20:22 UTC)

Record a real change as a separate `stage=switch`, `outcome=switched` row, with `from_question_key`, `to_question_key`, the previous `attempt_id` (null at screen-only triage), `switch_kind` (substantive_attempt, pre_attempt_triage, after_verified, resume), `disposition` (pause, abandon, verified, prior, duplicate), and reason. A frozen candidate still awaiting review is a pause, not a failure. Count only distinct canonical endpoints and observed receipts; parallel event ordering is not evidence of a switch. Do not estimate historical switch counts from the absence of receipts.

`event_overrides.json` is a versioned interpretation of specific vetted raw events without rewriting the append-only journal. `question_aliases.json` merges only exact, reviewed synonyms. The summarizer separately exposes screened-inferred-only, carry-in, documented attempt and switch counts, published/verified with attempts, scientific status, latest workflow outcome and publication-link completeness. A duplicate rediscovery does not retract a prior proof. Distinct source questions may legitimately link to one note; note-link counts are a diagnostic, not a proof of mathematical identity.

### Fixed-age follow-up

Run `python statistics/followup.py --cutoff YYYY-MM-DDTHH:MM:SSZ` from the repository root. The primary 7- and 30-day analyses use only questions whose first recorded prospective nonduplicate screen is explicit; the sensitivity analysis also includes inferred first screens. A question enters a window denominator only after its full window has elapsed. For interval-recorded enrollment or outcomes, ambiguous deadline crossings and attempts definitely predating enrollment are reported separately, not imputed. Corrections observed by the question's own deadline change its scientific endpoint; later corrections remain visible in the as-of report. The first possible 7-day maturity is 2026-12-29 21:18 UTC, and the first possible 30-day maturity is 2027-01-21 21:18 UTC. Until any eligible denominator matures, the age-matched ratios are null, not zero. These are descriptions of our adaptively selected and recorded questions, not a fixed-task benchmark.

### Independent review quality (from 27 December 2026, 17:52 UTC)

See [reviews/README.md](reviews/README.md) for the prospective review/adjudication log, fixed control sample, historical linkage summary, and metrics with explicit denominators. Review receipts and PASS verdicts do not establish correctness or independent reviewer accuracy. Mathematical and statement defects, prior-work discoveries, and minor editorial corrections are separate outcomes. The random published-note pilot estimates detected defects in current versions, not historical reviewer error without matched versions.
