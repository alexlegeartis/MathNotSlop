# Polynomial Precision Does Not Determine an Isotropic Polytope from Its Central Sections

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

[Full proof](proof.md) · [PDF](note.pdf) · [LaTeX source](note.tex) · [Citation](CITATION.bib)

## Original question

The [2013 AIM list, §10(2), p. 6](https://aimath.org/pastworkshops/sectionsconvexproblems.pdf#page=6) asks whether polynomial precision in the volume-normalized areas of all central hyperplane sections ensures Hausdorff recovery for isotropic symmetric polytopes with polynomially many facets.

## Result

No. Truncating two opposite cube vertices and restoring isotropy produces a pair with at most \(2d+2\) facets and Hausdorff distance above \(1/4\). The normalized central-section data differ uniformly by at most \(\exp[-\tfrac12d\log d+O(d)]\). The counterexample uses either covariance identity or unit volume and scalar covariance. It addresses §10(2), not the separate exact moment-identification problem §10(1) or noiseless reconstruction.

[UnsolvedMath's partial treatment](https://www.unsolvedmath.com/problems/AIM-CONVEX_GEOMETRY-0010) proves conditioned stability, and gives a scaled-cube obstruction only without a fixed normalization. Its notes leave the fixed-scale problem open.

## AI Usage

OpenAI Dot developed the opposite-cap construction, proved the uniform estimates and isotropic normalization, checked the original and adjacent work, and drafted the proof.

## AI Reviewers

An independent OpenAI reviewer checked the cap-slice and isotropic-perturbation estimates and the fixed-scale counterexamples.
