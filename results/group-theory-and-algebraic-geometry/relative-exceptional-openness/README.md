# The geometric exceptional locus in a projective family

**Problem.** Is the condition that every subvariety of a geometric fiber be of general type Zariski open, rather than just [Zariski-countable open](https://doi.org/10.1112/jlms.12847)? In particular, does the set of [quintic surfaces containing a rational or elliptic curve](https://math.stanford.edu/~vakil/snowbird/izzetjun21.pdf#page=9) form an algebraic locus?

**Answer.** Yes in characteristic zero. In the total space we compute a single closed set whose fibers are the unions of the positive-dimensional subvarieties not of general type. Even among all quintics in three-space, the surfaces containing an integral curve of geometric genus zero or one form a proper Zariski closed subset. In every projective family of fiber dimension at most two the algebraically hyperbolic locus is Zariski open.

**Method.** A vertical boundary lets an absolute exceptional-set computation control a dense open of the base. Recursion gives finitely many families of witnesses and one positive lower bound for the canonical slope. Takayama's specialization inequality keeps each marked point on a positive-dimensional exceptional subvariety.

**Scope.** With boundary, the fiberwise exceptional set is constructible but need not be closed. We do not assert openness of Brody or Kobayashi hyperbolicity or equivalence with algebraic hyperbolicity in general.

**Status:** Proof via reduction to [the geometric exceptional-set algorithm](https://opensmallproblems.github.io/notes/computing-geometric-exceptional/) and [Takayama’s lower semicontinuity theorem](https://www.mathsoc.jp/section/algebra/algsymp_past/algsymp08_files/takayama.pdf#page=2). The former uses the cited preprints on Vojta, minimal models and log abundance. Not formalized in Lean.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
