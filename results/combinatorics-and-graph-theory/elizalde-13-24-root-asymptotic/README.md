# An alternative proof of sharp root growth for 13–24 avoidance (2005)

If $A_n$ counts permutations avoiding the vincular pattern $13$–$24$, then

$$\log A_n=n\log n-n\log\log n+(\log2-1)n+O(n\log\log n/\log n).$$

In particular, $(\log n)A_n^{1/n}/n$ tends to $2/e$. The precise estimate was proved by [Zixuan He (20 December 2026)](https://worldresearchstate.com/research/papers/WRS-P011052/v/1/) in response to [Elizalde, §7 (2005)](https://arxiv.org/pdf/math/0505254v1#page=13), before this note's original public date of 24 December 2026. We retain an alternative derivation, not a historically new resolution. The revised upper proof uses a direct maximal disjoint-ascent encoding rather than the earlier normalization of increasing runs. It is not a multiplicative equivalent for $A_n$.

[PDF](note.pdf) · [TeX](note.tex) · [Proof](proof.md) · [References](refs.bib) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/7ca2beccc7251b50faeac2658c381470c6c4ab94/results/combinatorics-and-graph-theory/elizalde-13-24-root-asymptotic/lean) · [BibTeX citation](CITATION.bib)

The Lean proof verifies the sharp logarithmic estimate and normalized count-root limit, with two explicitly typed established inputs (Boretsky et al. rank-order estimate and He's dyadic disjoint-pair estimate). All seventeen modules were independently replayed. Prior Lean: [Loevseth's coarser growth theorem](https://github.com/ZackaryLoevseth/ds-permutations-lean/blob/56ff5ccf5e88408f92ff5639aad1c9505dee6232/DS/Statements.lean#L80-L83), 26 December 2026, and the [trureturing Wilf-equivalence result](https://github.com/the-omega-institute/trureturing/blob/d2dd4123107e0746ea8e604258cd47185e586d69/D5/S3/Combinatorics/Permutation/BeatonBrittWilfEquivalence.lean#L629-L630), distinct from the sharp asymptotic.

Research led by OpenAI Dot. First published 24 December 2026; revised 31 December 2026.
