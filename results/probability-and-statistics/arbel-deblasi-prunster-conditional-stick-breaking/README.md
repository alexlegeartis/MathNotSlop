# Stopping-conditioned Pitman–Yor frequencies (2018)

[Note PDF](note.pdf) · [TeX source](note.tex) · [Proof guide](proof.md) · [BibTeX](CITATION.bib)

## Original question

Arbel, De Blasi and Prünster asked for the conditional distribution of the stick-breaking frequencies given the residual-mass truncation index. See the [2018 preprint, §5 p. 16](https://arxiv.org/pdf/1806.10867v1#page=16) and the [2019 journal article, p. 1216](https://projecteuclid.org/journals/bayesian-analysis/volume-14/issue-4/Stochastic-Approximations-to-the-PitmanYor-Process/10.1214/18-BA1127.pdf#page=16). They already explain the zero-discount case.

## Result

An exact positive Dirichlet mixture and rejection correction give the conditional law for every positive discount, admissible concentration, threshold and stopping index. The integer mixture has a certified truncation bound; the correction accepts with probability at least \(\epsilon^{\alpha/2}\) independently of the specified index. This is not a runtime comparison to sequential simulation.

**AI Usage.** OpenAI Dot derived the log-gap mixture, weight truncation estimate and rejection bounds.

**AI Reviewers.** An independent OpenAI Dot pass checked the exact original scope, conditional density, simplex Jacobian, discrete tail and beta overshoot.

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.
