# All projections of Brownian double times (2015)

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale. Suggested significance: ★★★★.

**Source.** Evans, Pitman and Tang, [2015 preprint, §§3.3–3.4 problem numbers](https://arxiv.org/pdf/1506.02021v1#page=25); [2017 journal text, Conjecture 4.3 and Open Problem 4.4](https://www.columbia.edu/~wt2319/Spans.pdf#page=23). Two original statements, one proof. A fixed direction and all directions simultaneously are different quantifiers.

**Theorem.** For Brownian motion in dimension 2 or 3, almost surely the projection in every direction of the off-diagonal double-time set in every open time interval has Hausdorff dimension 1 or 1/2, respectively. No direction is exceptional, including the coordinate axes. Dimension one does not assert positive projected Lebesgue measure. Rosen's set dimension and the previous Marstrand, coordinate and span direction results are credited, not rediscovered.

**Proof.** Independent bridge residuals on two time windows yield joint-density bounds by Cartesian grids; strip area on annuli yields uniform moment bounds; a net and independent time blocks finish. Not the [one-dimensional span-invariance note](https://mathnotslop.github.io/notes/evans-pitman-tang-brownian-span-invariance/).

**AI Usage.** OpenAI Dot developed the proof. A separate AI reviewer checked the Gaussian conditioning, grid integrals, local-time construction, simultaneous Frostman estimates, localization and original scope. No Lean or human certification is claimed.

[Proof](proof.md)
