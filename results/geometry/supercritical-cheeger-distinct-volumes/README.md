# Two optimal volumes in a supercritical Cheeger problem (2022)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 22 December 2026; revised 1 January 2027.

We construct a bounded planar Jordan domain with no necks at any radius up to its inradius and two global $p$-Cheeger minimizers with different areas for some $p>1$. This answers the question of Caroccia and Saracco (2022) about uniqueness of the optimizing volume. Their suggested thin rectangular arm gives two extreme prescribed-curvature minimizers and an affine lower bound for perimeter. Strict convexity excludes intermediate optimizing areas, and compactness forces coexistence at a transition exponent.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/6888996faec32e0a8afc240b49f1dcfb574c9e64/results/geometry/supercritical-cheeger-distinct-volumes/lean)

[Caroccia and Saracco (2022), §4.1, p. 13 in v1](https://arxiv.org/pdf/2207.02044v1#page=13), [v3 p.14](https://arxiv.org/pdf/2207.02044v3#page=14), published in 2023. They suggested the thin-arm geometry but left the original question of single-valued optimal volume for $p>1$ open. Leonardi–Saracco's earlier prescribed-curvature theory supplies the extremal disk unions; the proof checks the exact polygon and derives coexistence by the closed-branch crossover argument.

## Verification

The Lean formalization verifies the construction, the exact geometric inequalities and the coexistence of distinct-area global minimizers against all Lebesgue-measurable positive-area finite-perimeter competitors. Eight established inputs remain explicit: the simple polygon case of the Jordan theorem [5, Theorem 63.4], polygon finite perimeter and disk area and perimeter [4, Sections 9.2–9.3], the full planar isoperimetric inequality [4, Chapter 14], existence and optimal-volume compactness [2, Proposition 3.1 and Theorem 2.5(2)], the extreme prescribed-curvature minimizers and uniqueness of the curvature at a fixed area [3, Proposition 2.2 and Theorems 2.3–2.4]. The exact erosion, no-neck paths, area gap and crossover are proved, not additional premises. Earlier Lean developments include the [full isoperimetric inequality](https://github.com/TauCetiProject/TauCeti/blob/768f87b168e94d31fff78d21993f3aae4a721dbf/TauCeti/Analysis/BoundedVariation/Isoperimetric/Basic.lean#L363) and [ball perimeter formula](https://github.com/TauCetiProject/TauCeti/blob/e9293ca26d8692fc879d77d602883b29ba1c2c8a/TauCeti/Analysis/BoundedVariation/Ball.lean#L250) in Tau Ceti's variation model, and the [ordinary Cheeger lower bound](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Geometry/Convex/InnerParallel/PlanarCheeger.lean#L1311) in PaperLib. These separate developments are not instantiated in the present coordinate model and do not establish the supercritical coexistence theorem. Thirteen modules were independently replayed and the six main axiom reports use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the explicit polygon, the global variational crossover argument and its Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established inputs and formal coverage, independently replaying thirteen modules. This is not human peer review.

## Revision history

The exact distance-to-complement erosion calculation replaces the earlier slice argument. We use the prescribed-curvature minimizers and closed optimal-volume branches directly, without any differentiability assumption on the isoperimetric profile. The conclusion is unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/cab6778f306ff4caef0ccefd4261fbafcc733bf3/results/geometry/supercritical-cheeger-distinct-volumes/note.pdf).
