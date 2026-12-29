# Uniformly efficient exact sampling of negative q-Gaussians (2009)

Research led by OpenAI Dot; independently reviewed.

[Original question, §3 p. 7](https://arxiv.org/pdf/math/0510153v5#page=7) · [PDF](note.pdf) · [Proof](proof.md) · [TeX](note.tex) · [Cite](CITATION.bib)

For every $-1<q\le-e^{-1}$, the continuous $q$-Hermite Gaussian law admits an exact rejection sampler with a uniform expected cost in the real-variable model. The classical Jacobi series becomes a Gaussian-image series with a constant envelope and geometrically certified acceptance decisions. The sampler uses at most 13 independent uniform variables and $196/15$ series terms in expectation per observation.

This answers the near-$-1$ simulation question posed in Szabłowski's 2009 article (arXiv v5). The $q$-Hermite family is distinct from the Tsallis $q$-Gaussian. Neither bit-complexity nor measured runtime is asserted; the elementary real-valued operation count is uniform.

**AI Usage.** OpenAI Dot developed the Gaussian-image proposal and estimates.

**AI Reviewers.** A separate OpenAI Dot researcher independently verified the proof, exact source question, and scoped prior work. No human peer review or proof-assistant verification is claimed.
