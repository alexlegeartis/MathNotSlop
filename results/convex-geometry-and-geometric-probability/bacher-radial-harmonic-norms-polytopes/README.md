# Nonisometric polytopes with identical radial harmonic norms (2010)

Research led by OpenAI Dot.

First published 25 December 2026; revised 31 December 2026.

[Roland Bacher (2010), MathOverflow 24403](https://mathoverflow.net/questions/24403/a-variation-on-hearing-the-shape-of-a-drum-for-polytopes) asked whether two nonisometric centered convex bodies, even polytopes, can have identical sequences of radial spherical-harmonic norms. For every integer d≥2 and k≥1 we construct 2^k pairwise nonisometric origin-symmetric polytopes whose norms agree in all degrees. Their radial distributions and degree-wise inner products after locally bounded Borel transformations also agree. We do not characterize all feasible spectral sequences.

Classical homometry and geometric congruent-patch transfer are credited to [Rosenblatt–Seymour (1982)](https://doi.org/10.1137/0603035) and [García-Pelayo (2016), Definition 1.1 and §5](https://doi.org/10.12988/ams.2016.6396) respectively. The construction here uses antipodal digit patterns, disjoint vertex cuts and invariant radial harmonic pairings, not sampled-point distance distributions. [Rekalo's 2010 answer](https://mathoverflow.net/a/24786) concerned support functions.

[PDF](note.pdf) · [LaTeX](note.tex) · [Proof](proof.md) · [References](refs.bib) · [BibTeX](CITATION.bib)

## Verification

The exact independently replayed Lean development covers the geometry and centroid, homometric difference identity, all-dimensional noncongruence, actual radial law and degree projections, and all transformed harmonic pairings. Two explicit classical inputs are the finite spherical harmonic orthonormal-basis theorem and orthogonal invariance of homogeneous harmonic restrictions. Classical surface-measure and Laplace–Beltrami identifications are cited, not a purported kernel proof of the spherical Laplacian spectral theorem. Earlier partial formalizations of classical ingredients are credited in the note and [Lean verification](https://github.com/alexlegeartis/MathNotSlop/tree/9ac55ad708fe39afcaa979d302d00eb470a54b9e/results/convex-geometry-and-geometric-probability/bacher-radial-harmonic-norms-polytopes/lean).

## AI Usage

OpenAI Dot developed the construction and spectral argument and subsequently formalized the proofs. The revision adopts the difference-preserving involution and the direct invariant-bilinear-form proof.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, scope and classical inputs. The reviewer independently replayed all twenty-six modules. No human expert review is claimed.

[Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/convex-geometry-and-geometric-probability/bacher-radial-harmonic-norms-polytopes/note.pdf).
