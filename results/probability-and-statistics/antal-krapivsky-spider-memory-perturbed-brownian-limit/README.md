# One-hole lattice walks: non-Gaussian limits and diffusion (2007)

Note 1978. First published 27 December 2026; revised 1 January 2027. Research led by OpenAI Dot.

An alternative derivation of the exact diffusive scaling limit of Antal and Krapivsky’s one-dimensional global lattice walks with maximal span equal to leg count. Blake Stone’s manuscript of 26 December 2026 already established the same doubly perturbed Brownian functional limit, non-Gaussian marginal under strict slowdown, exact diffusion coefficient and mean range amplitude. Here the lattice argument compresses fresh-site departures and analyzes the physical clock instead of using Stone’s continuous-time affine vacancy corrector. The non-Gaussian arguments use the same exponential-time cosine mechanism and closely related maximum bound; the integral derivations of the range and diffusion differ. Stone also gives broader finite initialization, all finite positive moment orders and monotonicity results for diffusion and range.

- [Antal–Krapivsky’s original question, §§III.D and V](https://arxiv.org/pdf/0705.2596v1#page=6)
- [Stone’s earlier manuscript, immutable 26 December commit](https://github.com/blakestone-x/math/blob/ce23d86965e52c977f536efe21609d36c5494e99/Probability/Antal-Krapivsky-Global-Molecular-Spiders-Perturbed-Brownian-Limit-Exact-Range-and-Diffusion-20261226/all-global.md)
- [Semenov–Olah–Stefanovic’s 2011 boundary/diffusive-period analysis](https://doi.org/10.1103/PhysRevE.83.021117), finite-time simulation and prior decomposition of the bipedal model, not the exact non-Gaussian limit.
- [PDF](note.pdf) · [TeX](note.tex) · [Proof](proof.md) · [Bibliography](refs.bib)
- [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/d8c39de1c6a64ceffc45ea3de39d699b789c2906/results/probability-and-statistics/antal-krapivsky-spider-memory-perturbed-brownian-limit/note.pdf)

The revision corrects attribution without changing the prior paper proof. Scope: fixed $L\ge2$, $S=L$, $0<r\le1$, stated finite source-like initialization. No priority/first-solution claim, broader-span or dimension claim, singular slowdown, biological or empirical application, or Lean verification claim for this proof.
