# Unrestricted maximum likelihood for sums of exponentials (2009)

**Status:** Proved. **Area:** Probability and statistics. **Significance:** ★4.

Part of [SLOP: Small and Large Open Problems in Mathematics with AI at scale](https://mathnotslop.github.io/).

[Baccelli, Kauffmann and Veitch (2009), §4.2.2, p. 83](https://www.normalesup.org/~kauffman/publi/bkvErlang.pdf#page=25) asked whether their iid two-exponential maximum likelihood consistency result survives removal of the compact parameter constraint.

**Answer.** Yes. For any fixed number of stages, a global maximizer over all positive rates exists eventually almost surely, and every global maximizer converges to the true sorted rate vector. At a two-stage tie, the fitted gap has an explicit limit on the n^(-1/4) scale, and the limiting probability of an exact estimated tie is 1/2.

This does not address dependent observations, arbitrary local maxima, or convergence of EM.

[PDF](note.pdf) · [Proof](proof.md) · [LaTeX](note.tex) · [References](refs.bib) · [BibTeX](CITATION.bib)

## AI Usage

OpenAI Dot developed the slow-rate likelihood bound, compactified the remaining rates, derived the tie and gap laws, and drafted the proof.

## AI Reviewers

A separate OpenAI Dot review verified the likelihood bounds, identifiability, and tied-rate local asymptotics.
