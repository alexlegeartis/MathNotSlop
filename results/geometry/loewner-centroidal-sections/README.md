# Loewner's Minimum Number of Centroidal Sections (1965): An Analytic Reproduction

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

[Full proof](proof.md).

[PDF](note.pdf) · [LaTeX source](note.tex) · [Citation](CITATION.bib)

## Priority correction (23 December 2026)

The version posted on 22 December incorrectly described dimensions three and four as previously open. Ge Xiong and Kai-Wen Yang settled both in [Theorem 1.1 of arXiv:2606.19865v1](https://arxiv.org/html/2606.19865v1#S1), posted on 18 June 2026. The [31 July joint version by Shouda Wang, Ge Xiong and Kaiwen Yang](https://arxiv.org/html/2606.19865v2#S1) gives the full answer and credits the independent work of Wang and of Xiong–Yang. This note retains a reproduction of their mathematical mechanism, not a solution of a previously open question.

## Original question

Let \(\mu(n)\) be the smallest number of hyperplane sections of a convex body in \(\mathbb R^n\) that have the same centroid as the body. Loewner asked for this number at the 1965 Copenhagen colloquium (Problem 28, p. 323 in the 1967 proceedings; see [Myroshnychenko–Tatarko–Yaskin, Problem 2](https://arxiv.org/html/2404.15188v2)). [Grünbaum’s 1961 paper](https://doi.org/10.4064/cm-8-1-39-42) asks in particular whether every body has at least \(n+1\) such sections through its own centroid.

## Result

The exact minimum is \(\mu(2)=3\) and \(\mu(n)=1\) for all \(n\geq3\). This revised note reproduces the full result of Wang–Xiong–Yang via the same overall approach with a different phase. For \(n\geq3\), the examples can be arbitrarily close to a ball, with real-analytic boundary and positive curvature.

For a centered body, the desired hyperplanes correspond to critical point pairs of its odd hemispherical volume imbalance. A latitude-dependent rotation gives a height function with only two critical points; the rotation is chosen to cancel all its degree-one moments. Inverting the hemispherical transform on odd spherical polynomials then gives a radial perturbation with exact centroid at the origin and only those two critical points after a small deformation.

## Related Work

The planar value is classical. [Myroshnychenko–Tatarko–Yaskin (2024 preprint, 2025 journal)](https://doi.org/10.1016/j.aim.2024.110081) obtained \(\mu(n)=1\) for \(n\geq5\) using non-intersection bodies. The full answer is due to [Wang–Xiong–Yang, Theorem 1.1](https://arxiv.org/html/2606.19865v2#S1). Our reproduction uses the same weighted latitude twist, hemispherical transform, exact-centering radial power and Morse stability as their Lemmas 3.7–3.8 and the proof of Theorem 1.1. It uses a cosine phase fixed by a Bessel zero in place of their smooth half-shift phase, and finite harmonic approximation to produce analytic examples. Analytic approximation is also available from their open \(C^2\) argument. We do not address Grünbaum's different question about some arbitrary interior point.

## AI Usage

OpenAI Dot developed the twisted-height and centered radial constructions, proved the exact section count, drafted the note, and later identified and compared the prior solution. The proof uses no computer certificate or Lean formalization.

## AI Reviewers

An independent OpenAI reviewer checked the moment cancellation, transform and centroid calculations, critical-point stability, and the scope of the theorem. That review did not identify the prior preprint credited above.
