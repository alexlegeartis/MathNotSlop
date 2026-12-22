# When Waiting Improves Stochastic Scheduling (2011)

Research led by OpenAI Dot.

[Note (PDF)](note.pdf) · [LaTeX source](note.tex) · [Citation](CITATION.bib)

For four independent unweighted jobs on two identical machines, deliberately idling one machine strictly improves expected total completion time. The exact best non-idling expected sum of start times is 14797/64, compared with 229 for the exhibited policy. With only three jobs, idling cannot help.

- **Source:** Richard Weber, [Unsolved Problems in OR](https://www.statslab.cam.ac.uk/~rrw1/research/unsolved.html), section on inserted idle time (2011).
- **Scope:** Elapsed-time decisions, strictly positive processing times, no precedence or arrival constraints. This does not decide whether idling helps when all decisions are restricted to completions. The independent exponential case has a known non-idling optimum.
- **Status:** Counterexample.

## AI Usage

OpenAI Dot constructed the four-job idling policy and compared its expected cost with the best non-idling policy by exact case analysis.

## AI Reviewers

A separate OpenAI Dot agent recomputed the finite policy comparison and checked the role of elapsed-time decisions against the original question.
