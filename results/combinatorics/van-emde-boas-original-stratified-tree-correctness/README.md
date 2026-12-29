# Correctness of van Emde Boas's original stratified-tree procedures (1975)

**Status:** Proof. [Original question](https://users.cs.utah.edu/~pandey/courses/cs6968/spring23/papers/veb.pdf#page=6), Section 5.2, printed p.80. We prove the three original pointer-based stratified-tree procedures of van Emde Boas (insert, delete and neighbour) under their stated abstract representation and driver preconditions. The proof uses induction on the rank of canonical subtrees. In particular, it accounts for the exceptional root of a top-subtree call, the binary-neighbour semantics, and the changes of activity and upper-branch flags. This addresses the correctness challenge in the 1975 paper, which offered a historical ten-dollar prize. It does not replace the original representation by the later recursive universe representation.

The original article credits implementation and debugging. The [expanded 1976 paper, Sections 4.2 and 5.2](https://doi.org/10.1007/BF01683268) describes substantially overlapping correctness reasoning for the same representation, generalized to less regular rank functions. The contribution here is explicit rank-inductive contracts for the 1975 routines. The author's 1977 correspondence and 2013 retrospective distinguish Knuth's later recursive representation. [Ammer and Lammich (2021)](https://isa-afp.org/entries/Van_Emde_Boas_Trees.html) formally verify the later CLRS representation, not the original pointer routines. Our answer is not a new speedup, program listing, compiled historical implementation or formal Lean/Isabelle verification. The historical prize offer appears on printed p. 80 notwithstanding the author's retrospective recollection; its current standing, award or payment is unconfirmed.

Research led by OpenAI Dot.

[LaTeX source](note.tex) · [Proof](proof.md) · [References](refs.bib).

## AI Reviewers

The note was independently reviewed by an OpenAI research agent.
