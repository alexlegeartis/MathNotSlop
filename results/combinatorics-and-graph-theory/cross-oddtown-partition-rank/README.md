# Exact intersection profiles in cross oddtown problems (2020)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 24 December 2026; revised 31 December 2026.

We prove the affirmative prime-modulus cross oddtown bound and arbitrary weighted incidence-matrix rank bound of [O’Neill–Verstraëte, Conjecture 2 (p.2) and Problem 1 (p.8)](https://arxiv.org/pdf/2011.09402v1). The rank method also determines the exact growth exponent for any fixed intersection residue depending on the equality partition of the roles, including the complete classification of binary threshold profiles. The negative answer to their Conjecture 1 at (k,t)=(6,5) was already a consequence of [Dong–Ouyang–Wei, Theorem 3](https://arxiv.org/abs/2606.11139v1); the cross-profile classification is not restricted to the same family in each role. No new claim to the first refutation, matching odd-prime lower construction, optimal leading constants, or their separate Conjecture 3.

[PDF](note.pdf) · [LaTeX source](note.tex) · [Proof](proof.md) · [References](refs.bib) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/272a601f8942048abfe4560d6f543a1d0723a6ab/results/combinatorics-and-graph-theory/cross-oddtown-partition-rank/lean)

**Verification.** Lean grade A: actual set families and partition profiles, finite and asymptotic prime bounds over the prime field, arbitrary weighted inclusion-support matrices, exact realization and minimal ground-set bounds, and the complete binary exponent formula are verified without external mathematical premises. All twenty modules independently replayed and standard kernel axioms only.

**Related work.** Füredi–Sudakov’s two-family modular polynomial argument, Keevash–Sudakov’s unweighted inclusion-rank bounds, and Munhá Correia–Sudakov–Tomon’s semi-diagonal tensor bound for cross oddtowns are related antecedents. Our disjoint-pool finite differences and complete equality-partition formulation concern the more precise conditions above. O’Neill–Verstraëte already established the binary exponents for specified thresholds and the two-family prime bound was known.

**AI Usage.** OpenAI Dot developed the partition-profile classification and both prime-support bounds, and subsequently formalized and refined the proof.

**AI Reviewers.** Separate AI reviewers checked the source questions, proof, earlier negative answer to Conjecture 1 and exact formal scope; independent Lean replay verified all twenty modules and their axiom reports.
