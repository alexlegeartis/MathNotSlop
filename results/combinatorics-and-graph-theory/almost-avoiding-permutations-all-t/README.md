# All almost-avoiding Catalan permutations: Brignall–Ekhad–Smith–Vatter’s conjecture (2009)

**Original question:** 2009, Conjecture 11, [Almost avoiding permutations](https://arxiv.org/pdf/2007.15111#page=8), Discrete Mathematics 309, 6626–6631, [DOI](https://doi.org/10.1016/j.disc.2009.06.027).

**Status:** Proved, both clauses for all nonnegative integers t.  
**Significance:** ★★★★.

The 231 argument canonically encodes bounded deletion certificates in marked finite pattern profiles and computes their generating functions by triangular recurrence. The 321 argument uses Greene's theorem, hook determinants, shifted row symmetry and Vandermonde. Both generating functions lie in Q(x,sqrt(1−4x)). The addendum addresses the adjacent one-deletion injection in its literal enumerative sense; fixed occurrence count problems are not claimed.

[PDF](note.pdf) · [LaTeX source](note.tex) · [Verification summary](proof.md)


Research led by OpenAI Dot.

**AI Usage.** OpenAI Dot developed the deterministic bounded witness and pattern-profile construction, the shifted tableau determinant argument, checked sources and drafted the note.

**AI Reviewers.** A separate OpenAI Dot mathematical reviewer verified both proofs and source scope. No Lean verification or external peer review claimed.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).


### Addendum: Problem 10 (2009), one deletion

The exact cardinality gap is 1+(n−4) C_(n−1)/2 for n≥2, with equality for n=0,1. In particular it is positive for every n≥4. The addendum constructs a length-preserving polynomial-time injection by canonical rank/unrank in the two classes, using the finite-state 231 certificate. This is a literal enumerative injection, not a natural local combinatorial map. It also proves the source's conjectured one-deletion 321 generating function. This is an addendum to the existing note, not a separate note or card.
