# AI-led mathematical discovery: research statistics

This directory records the discovery process, including unsuccessful work. The initial historical corpus contains 630 note cards at the pinned baseline in `baseline.json`. These cards are not necessarily 630 distinct, newly solved questions. Historical screening and attempt denominators were not recorded exhaustively; do not infer a historical success rate from the corpus count.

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
- `events.jsonl`: append-only, normalized prospective events; the raw working records are not published.
- `retrospective.jsonl`: explicitly incomplete historical reconstruction.
- `event.schema.json`: normalized event specification.
- `summarize.py`: reproducible counts and ratios, excluding retrospective entries.

Events use UTC timestamps and pseudonymous research lanes. Do not copy private chats, hidden instructions, raw working notes, credentials, or personal account data. Only bibliographic identifiers, concise mathematical outcomes, non-sensitive reasons and public note references enter the public dataset.

## Reporting

At a fixed cutoff report: number of distinct questions screened; rejected as already solved or duplicate; number substantively attempted; attempts and switches; verified full novel candidates; published full novel questions; conditional/partial results; failed proofs, late prior-art discoveries, corrections, unresolved and abandoned questions. Report both end-to-end yield (verified full questions / distinct screened questions) and mathematical success rate (verified full questions / distinct attempted questions) with denominators. Show the unresolved count and follow-up window. Distinguish events, attempts, questions, and note cards. Report counts for the historical corpus separately.

The comparison is descriptive of an adaptively selected research process. It is not a pass@k or benchmark success rate on a fixed random sample of all open mathematics.

### Initial retrospective import

The first reconstruction contains 92 distinct question keys from one topology/analysis research lane, based on accessible historical records. Of these, 35 were abandoned, 21 were found already solved, 33 had a checked candidate (not necessarily full or novel), 2 were reported published, and 1 was awaiting independent audit. These classifications are historical lane reports, not a random sample or a project-wide success rate. With no verified full-question crosswalk yet, candidate and publication entries are conservatively not counted as new solved questions. Historical dates have day precision; UTC event timestamps mark reconstruction, not original discovery time.
