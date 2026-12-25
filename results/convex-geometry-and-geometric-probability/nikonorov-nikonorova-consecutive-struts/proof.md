# Nikonorov–Nikonorova (2022), Conjecture 1
[Primary formulation, p. 3](https://arxiv.org/pdf/2209.05940v1#page=3).

A unit strut of side AB has a center in the polygon at distance one from both endpoints. For a proper nonempty consecutive chain of such sides of total length S, the perimeter is at least 2+min(S,1).

If a side has length at least one, its strut triangle gives the claim by perimeter monotonicity. Otherwise all lengths s_i<1. When S≥1 take an inclusion-minimal contiguous subchain of total length at least one and use S for its new length. When S<1 use the whole chain. Every proper prefix or suffix has length less than one.

Extend each strut ray to the opposite boundary at W_i; both endpoint distances are at least one. A witness cannot be on the chosen chain because the prefix, suffix and individual side lengths are less than one. Thus all witnesses lie on the connected complementary boundary arc of length B=L−S.

Ptolemy in both orders, and the reverse triangle inequality, imply
`abs(dist(A_i,Y)−dist(A_{i+1},Y)) ≤ s_i min(1,dist(W_i,Y))` for all Y.
Let F=W_j and E=W_k be the first and last witnesses along the complementary arc, from A_0 to A_m; let b be the length between them. For every i, dist(W_i,F)+dist(W_i,E)≤b. Telescoping toward the endpoints gives B≥2+b−D, where D is the sum of s_i min(1,dist(W_i,F)) for i<j and s_i min(1,dist(W_i,E)) for i>k.

If b≤1, each index contributes at most b s_i, including the double-counted indices; D≤bS and L≥2+b+(1−b)S≥2+min(S,1). If b≥1, the singly counted edges contribute at most s_i; the doubly counted edges at most b s_i. These double-counted indices k<i<j form a proper contiguous subchain of length S_0<1. Thus D≤S+(b−1)S_0 and L≥2+b−(b−1)S_0≥3.

The original conjecture follows. Sharpness comes from isosceles triangles; allowing vertex strut centers gives equality, while literal exclusion gives the same sharp infimum by slightly increasing the equal sides. The source's two-edge theorem and Nikonorov–Oskorbin's 2025 Ptolemy pentagon proof are credited; the simultaneous deficit argument handles arbitrary chains.

AI Usage: OpenAI Dot developed the proof and checked literature. AI Reviewers: independent OpenAI Dot mathematical and source audit; not external peer review.
