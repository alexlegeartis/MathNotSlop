# Independent review: usefulness and reliability

This is a prospective study of mathematical and priority checks, separate from the discovery-attempt ledger. A second AI saying PASS is not independent proof of correctness. A reviewer may confirm a proof, identify a defect, narrow the claimed result, discover prior work, or raise an objection which later turns out to be unfounded. These outcomes must not be merged.

## Recording protocol

- Before review, freeze the exact statement, proof and original source, record the question and attempt identifiers, and hash the candidate's source (or immutable Git revision). Record whether the author considered this version ready for publication, not a draft explicitly requesting help.
- Record each review, including PASS, FAIL and HOLD, even when nothing changes. Specify separate scopes: mathematical proof, original-statement fidelity, priority, exposition. Record whether the reviewer was a different researcher and whether previous verdicts were hidden. A reviewer sees the candidate proof; "blind" means blind to prior verdicts, not blind to the proof.
- Record specific objections with severity (critical: conclusion false or proof invalid; major: meaningful gap or scope/priority change; minor: exposition or metadata). Record the relevant claim or lemma, and what change is requested. Do not treat discovering an earlier proof as a mathematical error.
- In a separate adjudication event, identify each confirmed issue, false alarm or unresolved objection. Include exact evidence or a verifiable reference, adjudication method, and resulting disposition (unchanged, revised, held, rejected, corrected after publication). A second AI agreeing is evidence, not a formal certificate; distinguish a mathematical counterexample, primary-source comparison, Lean verification and human expert review.
- Record a missed issue if discovered after PASS, on the same candidate version where possible. Do not attribute a later new external publication to an earlier reviewer error. Do not infer a missing version, time, independence, ground truth or cost; use null/unknown. Record observed elapsed time only when available.
- Preserve public corrections and original permanent note numbers. Do not silently reclassify a scope-restricted result as a full proof. A material unresolved objection blocks publication or warrants a visible hold/correction on an already published note until independently resolved.

## Comparison and validation

We measure *effect*: the fraction of reviewed publication-ready candidates for which confirmed mathematical/statement defects led to revision, hold or rejection; separately, the fraction whose novelty assessment changed because of earlier work. Report the number of recorded reviews, reviewed candidates, and confirmed issue episodes, not only successful notes. Do not infer either incidence from keyword hits in old records.

We measure objection precision only on adjudicated objections: confirmed / (confirmed + false alarm), separately for math/statement versus priority/exposition. Report unresolved objections and the adjudication coverage. A PASS is not counted as a true negative without an independent control check. For missed-error estimation, preselect 10% of new PASS candidate versions (SHA-256 of the candidate-version ID, interpreted modulo 10 equals zero) for a second reviewer blinded to the first verdict. This is a control audit, not a publication-without-review experiment. Record all selected cases, including incomplete controls. Do not combine risk-driven extra audits with the random control cohort. At comparable scope, the fraction of completed controls with confirmed missed material issues is an estimate for that selected cohort, not the whole literature. Where there is no independently adjudicated reference, report unknown rather than a false-negative or false-positive rate.

As a separate retrospective pilot, the deterministic sample in `legacy-pilot.json` audits **current published versions**. It is useful for detecting problems in the corpus, not necessarily for attributing the problem to a past reviewer when version identity is missing. Risk-targeted audits of prize, high-significance and uncertain notes are not merged with that sample. Use existing ordinary review lanes; do not launch an expensive mass formalization merely for this measurement. Critical high-impact cases remain prioritized.

## Files

- `schema.json`, `events.jsonl`: prospective append-only review, objection, adjudication, and control-audit evidence. A review episode may cover multiple explicitly linked original questions sharing one proof; count the episode once, not once per question.
- `legacy-summary.json`: counts of historical discovery-log *review receipts* and mechanically linked later negative corrections. Historical counts are not an independent review accuracy estimate. The audit is incomplete and outcomes may reflect source access or subsequent priority research.
- `legacy-examples.jsonl`: a few manually verified example receipts with linked original event IDs. These are illustrative selected examples, not a sample on which to compute a rate.
- `legacy-pilot.json`: fixed deterministic random audit sample and exact source snapshot. Outcomes are recorded as subsequent events; no replacements for difficult notes.
- `summarize.py`: reports observed denominators, coverage, and null ratios when no adjudication supports an estimate.

Start of prospective logging: 27 December 2026, approximately 17:52 UTC. Earlier observations retain their original timestamps and limitations.
