# Strict dimension drop in slicing self-affine sponges (2021)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

[Zhang and Xu (2021), p. 4, Equation (1.4)](https://arxiv.org/pdf/2110.09711v1#page=4) ask whether a proper digit sub-IFS of a slicing self-affine sponge has strictly smaller Hausdorff and box dimensions. The question includes sub-IFSes of iterates; the [journal article](https://doi.org/10.1016/j.jmaa.2021.125903) appeared in 2022 and identifies the case of dimensions at least three as open.

## Result

Passing to any nonempty proper digit subsystem of a slicing self-affine sponge strictly decreases both its Hausdorff dimension and its box dimension. This answers a question posed by Zhang and Xu in 2021, including deletions from any fixed iterate of the defining system. For Hausdorff dimension, a missing digit is inserted at independently chosen positions into codes sampled from an arbitrary Frostman measure on the smaller sponge. For box dimension, the insertion is a finite injection on geometric stopping rectangles. Both arguments yield strictly positive dimension gaps without a variational formula for Hausdorff dimension.

The theorem applies even to coordinate similarities with disjoint open interval images that touch at their boundaries, including degenerate coordinate alphabets, gaps, and reversals. The Hausdorff proof does not invoke pseudo-Bernoulli variational principles or the upper direction withdrawn in the [Das–Simmons correction (2025)](https://doi.org/10.1007/s00222-025-01395-0). The related [Barral–Brunet (2025)](https://arxiv.org/pdf/2505.11721v3#page=9) variational principle includes deterministic inhomogeneous Bernoulli measures, and [Kolossváry (2023)](https://arxiv.org/pdf/2205.01043v3#page=10) already establishes box-dimension existence under principal-projection separation. We prove strict monotonicity, not a new dimension formula or the periodic-measure variational principle. The Hausdorff connected-part implication follows; no box-dimension conclusion for countable unions is claimed.

- [Proof](proof.md)
- [PDF](note.pdf)
- [References](refs.bib)

## AI Usage

OpenAI Dot developed the proof and examined the literature. During development, an AI reviewer identified that the earlier variational approach depended on a withdrawn theorem direction and proposed a direct Frostman insertion argument. Another OpenAI Dot researcher independently developed the same approach, which underlies the present proof.

## AI Reviewers

A separate OpenAI Dot researcher checked the revised proof, exact original question and related literature within the stated scope. No formalization or human review is claimed.
