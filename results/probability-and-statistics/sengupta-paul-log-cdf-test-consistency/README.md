# Consistency of the log-CDF concavity test (2005)

Note 2457. First published 30 December 2026; revised 1 January 2027. Research led by OpenAI Dot.

We prove that Sengupta and Paul's log-CDF least-concave-majorant test with its Section 4 cutoff is inconsistent against some absolutely continuous distributions supported on [0,1] whenever rank weights are bounded above and away from zero, for every fixed \(0<\alpha<1\). Continuous nonnegative weights \(w(j/n)\) positive on \((0,1]\) give consistency against every continuous non-log-concave life distribution exactly when \(w(0)=0\), so Table 1's constant weights are inconsistent and Table 2's logarithmic weights are consistent on continuous distributions. If atoms are allowed, no admissible finite nonnegative rank weights give universal consistency with the same cutoff. This addresses the log-CDF test, not the separate TTF test. No firstness claim.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Sengupta–Paul's original question, p. 9](https://anson.ucdavis.edu/~debashis/techrep/logconca.pdf#page=9)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/2e4883c19d46d819a585066798d037bf6318d592/results/probability-and-statistics/sengupta-paul-log-cdf-test-consistency/lean)
- [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/eb3fe3ed9b1115f0dc791d16b292cdeb59fbe52c/results/probability-and-statistics/sengupta-paul-log-cdf-test-consistency/note.pdf)

Forty exact modules independently replayed. Grade B for the complete theorem with two explicitly typed established inputs: DasGupta's normalized-exponential representation of uniform order statistics and the finite fixed-sample-size cutoff limit from Sengupta and Paul. The text also justifies the latter with admissible weights and identifies the finite-node statistic with the source LCM. These two source-model steps are not claimed as separate Lean proofs. Positivity or convergence to zero of the cutoff sequence as sample size grows, the compact absolutely continuous counterexample, the continuous-weight classification, the exact Table 2 extension and the two-atom obstruction are verified in the actual probability models.
