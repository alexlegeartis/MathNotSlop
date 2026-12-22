# Loewner's Minimum Number of Centroidal Sections (1965)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

[Full proof](proof.md).

[PDF](note.pdf) · [LaTeX source](note.tex) · [Citation](CITATION.bib)

## Original question

Let \(\mu(n)\) be the smallest number of hyperplane sections of a convex body in \(\mathbb R^n\) that have the same centroid as the body. Loewner asked for this number at the 1965 Copenhagen colloquium (Problem 28, p. 323 in the 1967 proceedings; see [Myroshnychenko–Tatarko–Yaskin, Problem 2](https://arxiv.org/html/2404.15188v2)). [Grünbaum’s 1961 paper](https://doi.org/10.4064/cm-8-1-39-42) asks in particular whether every body has at least \(n+1\) such sections through its own centroid.

## Result

The exact minimum is \(\mu(2)=3\) and \(\mu(n)=1\) for all \(n\geq3\). The note supplies the missing dimensions three and four and a uniform construction in all dimensions \(n\geq3\). In those dimensions the examples can be arbitrarily close to a ball, with real-analytic boundary and positive curvature.

For a centered body, the desired hyperplanes correspond to critical point pairs of its odd hemispherical volume imbalance. A latitude-dependent rotation gives a height function with only two critical points; the rotation is chosen to cancel all its degree-one moments. Inverting the hemispherical transform on odd spherical polynomials then gives a radial perturbation with exact centroid at the origin and only those two critical points after a small deformation.

## Related Work

The planar value \(\mu(2)=3\) is classical. [Myroshnychenko–Tatarko–Yaskin (2024 preprint, 2025 journal)](https://doi.org/10.1016/j.aim.2024.110081) obtained \(\mu(n)=1\) for \(n\geq5\) by constructing non-intersection bodies. Dimensions three and four are listed as open in [Huang et al. (2026)](https://arxiv.org/abs/2606.04482) and [Haddad–Jiménez–Villa (2026)](https://doi.org/10.1007/s12220-026-02570-2). This note concerns sections through the body's centroid, not the different question about some arbitrary interior point.

## AI Usage

OpenAI Dot developed the twisted-height and centered radial constructions, proved the exact section count, checked primary and recent literature, and drafted the note. The proof uses no computer certificate or Lean formalization.

## AI Reviewers

An independent OpenAI reviewer checked the moment cancellation, transform and centroid calculations, critical-point stability, and the scope against the 2026 literature.
