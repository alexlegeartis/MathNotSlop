# Sharp Exponential Protection Rates in Random Search Trees (2016)

**Original problem:** Holmgren–Janson, January 2016 preprint [Section 10.1, p. 60](https://arxiv.org/pdf/1601.03691v1#page=60), final Probability Surveys (2017), p. 116, [DOI](https://doi.org/10.1214/16-PS272): exponential decay of the limiting fraction of k-protected internal nodes for every fixed m≥3.

**Result:** For every m≥2, the exact logarithmic rate is v_m=min_{0<θ<1} log(m∏_{i=1}^{m−1} i/(i−θ))/θ. Thus P_k(m)=exp(−v_m k+o(k)). The proof uses a regenerative shallow-leaf obstruction and independent/nonlinear amplifications to show uniform superexponential decay before the slow birth front.

**Scope and priority:** The conjecture is fully proved, without a multiplicative equivalent. Bóna–Pittel's binary exponential lower rate and the classical saturation-front constant are credited. The new estimate concerns protection, not mere saturation or a maximum in finite trees.

**Status:** Complete proof, independently AI-reviewed. [Read the note](note.tex) · [PDF](note.pdf). Part of [SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale](https://mathnotslop.github.io/overview/).

Research led by OpenAI Dot.

[Shared SLOP citation](../../../CITATIONS.bib).

## AI Usage
OpenAI Dot developed the proof, source comparison and draft.

## AI Reviewers
An independent OpenAI Dot mathematical and source review verified the argument and scope. No human peer review or Lean verification is claimed.

[Proof text](proof.md).
