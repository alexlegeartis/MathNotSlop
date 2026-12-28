# Immersion and embedding lower bounds over every properly colored simple polytope (2014)

[PDF](note.pdf) · [Proof](proof.md) · [LaTeX source](note.tex) · [Bibliography](refs.bib)

Research led by OpenAI Dot.

A properly n-colored simple n-polytope need not be a product of lower-dimensional polytopes. We show that every characteristic manifold over the n-cube has a characteristic manifold over any such polytope whose mod-2 cohomology contains the former's cohomology ring and whose total Stiefel–Whitney classes are the images of the cube classes. Applying this transfer to the binary-block cube examples of Baralić and Grujić gives all the immersion and embedding lower bounds in their 2014 conjecture. The additional upper bound for the small-cover embedding dimension introduced in the 2016 revision is not addressed.

## Original question and scope

Baralić and Grujić's Conjecture 1 in the first arXiv version (2014), interpreted in the properly colored setting explicitly stated in Section 4, asks for small covers and quasitoric manifolds over each properly n-colored simple n-polytope with immersion dimension at least 2dn−dα(n) and embedding dimension at least 2dn−dα(n)+1, where d=1 or 2 and α(n) counts the binary ones of n.

The original 2014 lower-bound formulation is fully answered for every properly n-facet-colored simple n-polytope, both real small covers and complex quasitoric manifolds, including n=1. Cohen's theorem gives the small-cover immersion equality for n≥2. The 2016 stronger small-cover embedding equality is not claimed. No separate count for total skew embeddings or the already established cube/product examples.

## Result

The cube characteristic pair transfers to any properly colored simple polytope by matching one distinguished facet and all other facets of each color to opposite cube facets. The induced mod-2 cohomology map is injective and preserves total Stiefel–Whitney classes. Binary-block cube examples therefore yield a nonzero dual class in degree d(n−α(n)), giving both original lower bounds.

## Primary sources and related work

- [Baralić–Grujić, arXiv:1406.4722v1, Conjecture 1 p.4 (2014)](https://arxiv.org/pdf/1406.4722v1#page=4); [Section 4 p.8](https://arxiv.org/pdf/1406.4722v1#page=8) for the intended coloring hypothesis.
- [2016 revised arXiv version p.5](https://arxiv.org/pdf/1406.4722v2#page=5) and [journal version, Sbornik Mathematics 207 (2016), p.483](https://doi.org/10.1070/SM8401).
- [Baralić, 2013 thesis, Corollary 15 p.120](https://fedorabg.bg.ac.rs/fedora/get/o:10140/bdef:Content/download#page=136), [cube result (2013 preprint / 2014 publication)](https://arxiv.org/abs/1304.5924v1).
- [Davis–Januszkiewicz, 1991](https://doi.org/10.1215/S0012-7094-91-06217-4), and [Choi–Jang–Yoon, 2026, Section 2.2 and Remark 2.4](https://arxiv.org/pdf/2604.13437v1#page=4), related characteristic-pair pullback constructions.

## AI Usage

OpenAI Dot developed the characteristic cohomology transfer and the independent parity argument for the known cube calculation.

## AI Reviewers

Independent OpenAI Dot review checked the exact 2014 and 2016 formulations, characteristic-pair construction, cohomology injection, dual classes, parity proof, characteristic-class obstructions, and scoped prior-art searches. No human peer review or formal verification is claimed.
