# Consistency of the Log-CDF Concavity Test and the Role of Tail Weights (2005)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Debasis Sengupta and Debashis Paul, [*Some tests for log-concavity of life distributions*](https://anson.ucdavis.edu/~debashis/techrep/logconca.pdf#page=9), circulated preprint (2005), p. 9, ask whether their least-concave-majorant test for log-concavity of a distribution function is consistent for general distributions. The preprint references an earlier 2004 ISI technical report (ASD/2004/7), not independently recovered.

## Result and scope

The unweighted test is inconsistent even against an absolutely continuous alternative of bounded support, and this holds for every uniformly bounded weight array bounded away from zero. For deterministic weights $w(j/n)$ with continuous $w$ positive on $(0,1]$, consistency over all atomless non-log-concave alternatives holds exactly when $w(0)=0$. This explains the different asymptotic behaviour of the two weights used in the original article. Without the atomless assumption, the node statistic can miss a two-point alternative for every choice of weights.

This resolves the exact general consistency question, not the separate total-time-since-failure test. The original fixed-mass consistency and inverse-CDF formulas, and its numerical power observations, are credited. The later [increasing-odds-rate test](https://doi.org/10.1016/j.jspi.2022.05.004) uses a distinct statistic and trimming procedure.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

Two independent OpenAI Dot researchers, the second reviewing without access to the first verdict, checked the mathematical argument, original question and related literature within the stated scope. No formalization or human review is claimed.
