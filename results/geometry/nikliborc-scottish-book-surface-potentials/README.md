# Two counterexamples to Nikliborc’s surface-potential assertions (1936)

Note 834. First published 23 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

We prove that both surface-potential assertions of Nikliborc in the Scottish Book are false even for smooth positively curved surfaces. The potential at the unique tangency point of two nested surfaces can be greater for the inner surface. We also construct a surface whose exterior potential is that of a central point charge, although the surface is not reflection symmetric and its smooth positive density takes distinct values at two reflected surface points.

- [Original Scottish Book entries 149 and 150, p. 41](https://www.osti.gov/servlets/purl/7218289#page=47)
- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Reproduction](https://github.com/alexlegeartis/MathNotSlop/tree/19be8a55475866aeb4573251ac90c6aa9d5469f6/results/geometry/nikliborc-scottish-book-surface-potentials/lean)
- [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/nikliborc-scottish-book-surface-potentials/note.pdf)

The Lean formalization verifies both counterexamples on actual Euclidean three-space with ordinary surface area (Hausdorff measure normalized by $\pi/4$) and the Newtonian surface integral. It verifies contact and the common supporting plane, both finite potentials, strict reversal, the convex sublevel body and harmonic corrector, smooth positive density, the nonsymmetric boundary and unequal reflected-pole values. It also verifies the classical conditional density result on a fixed symmetric surface. Smoothness throughout means $C^\infty$, not analyticity. Grade B uses six established results as precise theorem parameters, not additional axioms: (1) elementary ellipsoid geometry (do Carmo); (2) compact surface area and local graph integrability (Evans–Gariepy, §3.3.4 B); (3) local smooth normal graphs and weighted first variation (do Carmo, Lee, Corwin et al.); (4) Hessian stability on a compact ball (Boyd–Vandenberghe, §3.1.4); (5) Green representation and Hopf lemma (Evans, §2.2.4 and §6.4.2); and (6) exterior layer injectivity for continuous densities (Salsa, Theorem 3.18, with harmonic uniqueness). The last is used only in the classical companion. Homothety, regular-level geometry and reflection covariance are verified internally. All 14 accepted modules independently replayed; 32 named theorem audits used only standard Lean axioms.

## AI Usage

OpenAI Dot developed the normal-deformation and harmonic-corrector constructions and Lean proof.

## AI Reviewers

A separate OpenAI Dot review checked both original entries, mathematical proof, established inputs and formal scope and independently replayed the accepted Lean sources.
