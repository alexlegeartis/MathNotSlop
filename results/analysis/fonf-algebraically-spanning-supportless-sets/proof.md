# A Hilbert hyperplane refutes Fonf's supportless-set question (1994)

Note 2007. Alexey Kravatskiy.

Research led by OpenAI Dot. First published 27 December 2026; revised 31 December 2026.

## Abstract

We give a negative answer to Fonf's 1994 question on nonattainment of suprema on closed bounded convex subsets of incomplete separable normed spaces. We construct a dense algebraic hyperplane of the real Hilbert space \(\ell^2\) in which each such nonempty subset admits a nonzero linear functional, continuous on the subset, that attains its maximum. The key is an algebraic spanning lemma for support points and a transfinite selection of one support point from each relevant set.

## The original question

For a nonempty convex subset \(C\) of a real normed space \(X\), write \(S(C)\) for its ordinary support points: points at which some nonzero norm-continuous linear functional on \(X\) attains its supremum on \(C\). For a weakly supported point a functional again attains its supremum, but one requires only the restriction of a linear functional to \(C\) to be continuous and nonzero. [Fonf (1994), p. 1173 and Theorem, pp. 1174–1175](https://www.researchgate.net/publication/243065750_On_Supportless_Convex_Sets_in_Incomplete_Normed_Spaces) proved that every incomplete separable normed space has a closed bounded convex set with dense closed linear span and no weakly supported points. His Corollary 2 obtains a stronger nonattainment property on the potentially smaller dense subspace given by the algebraic span of that set. At the end he asks whether every incomplete (separable) normed space \(M\) itself contains a closed bounded convex subset \(W\) such that

> “each nonzero linear functional \(f\) on \(M\) with continuous restriction \(f/W\) does not attain its supremum on the set \(W\).”
>
> [Fonf (1994), final Question, p. 1176.](https://www.researchgate.net/publication/243065750_On_Supportless_Convex_Sets_in_Incomplete_Normed_Spaces)

The nonzero condition is on \(f\) itself, not on its restriction to \(W\). We give a negative answer. Throughout, the convex sets under consideration are nonempty, and \(\operatorname{span}\) and \(\operatorname{aff}\) denote algebraic linear and affine hulls.

**Theorem 1.** There is a proper dense real algebraic hyperplane \(M\) of \(H=\ell^2(\mathbb N;\mathbb R)\) such that every nonempty bounded relatively closed convex subset \(W\) of \(M\) admits a nonzero algebraic linear functional \(f:M\to\mathbb R\) that is continuous on \(W\) and attains its supremum there. If \(\operatorname{aff} W=M\), \(f\) can be taken norm-continuous on all of \(M\). In particular, \(M\) is an incomplete separable normed space refuting Fonf's final question.

## An algebraic spanning lemma

The idea is to select a hyperplane meeting the support set of every closed bounded convex set in \(H\) which affinely spans \(H\). For this selection we need algebraic, not just topological, spanning by the support points.

**Lemma 1.** If \(C\subset H\) is closed bounded convex and \(\operatorname{span}(C-C)=H\), then \(\operatorname{span} S(C)=H\).

**Proof.** A closed bounded convex subset of a Hilbert space is weakly compact. Indeed, for \(R\geq0\) the bounded linear functionals \(u\) with \(|u(x)|\leq R\lVert x\rVert\) form a closed subset of the compact product \(\prod_{x\in H}[-R\lVert x\rVert,R\lVert x\rVert]\), because additivity and homogeneity are closed conditions. By Riesz representation this space, with pointwise convergence, is the ball of radius \(R\) in \(H\) with its weak topology. Hahn–Banach separation makes every norm-closed convex set weakly closed. A bounded such set is therefore weakly compact.

It follows that \(D=C-C\) is weakly compact, being the image of \(C\times C\) under subtraction. The weak topology is Hausdorff, so \(D\) is norm-closed. It is also bounded, convex, symmetric, and contains zero. Since \(\operatorname{span} D=H\),

\[
H=\bigcup_{n=1}^{\infty} nD.
\]

To see this, express a point of the span as \(\sum_{j=1}^k a_jd_j\), \(d_j\in D\); for \(n\geq\sum_j|a_j|\), \(n\geq1\), dividing by \(n\) gives a convex combination of signed points of \(D\) and zero. By Baire's theorem some closed dilate \(nD\) has nonempty interior. Thus \(D\) has an interior point \(u\). If the ball of radius \(\varepsilon>0\) around \(u\) is in \(D\), each \(x\) with \(\lVert x\rVert<\varepsilon/2\) is the midpoint of \(u+2x\) and \(-u\), both in \(D\). In particular, zero is interior.

For any \(x\ne0\), the nonnegative parameters \(t\) with \(tx\in D\) form a nonempty closed bounded subset of \(\mathbb R\). Its maximum \(t\) is positive, and \(tx\) is on the boundary of \(D\). By geometric Hahn–Banach there is a nonzero continuous functional \(g\) with \(g(tx)=\sup_D g\). Write \(tx=a-b\) with \(a,b\in C\). For any \(z\in C\), both \(z-b\) and \(a-z\) belong to \(D\). Comparing their \(g\)-values with \(g(a-b)\) gives \(g(b)\leq g(z)\leq g(a)\). Thus \(a,b\in S(C)\), witnessed by \(g\) and \(-g\), respectively. Since \(x=(a-b)/t\), the support points span \(H\). \(\square\)

## Proof of the main result

**Proof.** Let \(\mathfrak c=2^{\aleph_0}\). The Hamel dimension of \(H\) over \(\mathbb R\) is \(\mathfrak c\): its cardinality is \(\mathfrak c\), and the square-summable vectors \((1,t,t^2,\ldots)\), \(0<t<1\), are linearly independent by finite Vandermonde determinants. Because \(H\) has a countable base, every closed set is determined by the basis elements contained in its complement. Hence there are at most \(\mathfrak c\) closed sets.

Enumerate the nonempty closed bounded convex subsets \(C\subset H\) with \(\operatorname{span}(C-C)=H\) as \((C_\alpha)_{\alpha<\kappa}\), where \(\kappa\leq\mathfrak c\) is the corresponding initial ordinal. Let \(L=c_{00}\), the dense countably dimensional subspace of finitely supported sequences, and fix \(y\in H\setminus L\). Use transfinite recursion to select

\[
x_\alpha\in S(C_\alpha)\setminus
\operatorname{span}\bigl(L\cup\{y\}\cup\{x_\beta:\beta<\alpha\}\bigr).
\]

The forbidden space has Hamel dimension at most \(\max(\aleph_0,|\alpha|)<\mathfrak c\), whereas Lemma 1 says that \(S(C_\alpha)\) spans \(H\). The selection therefore exists at every stage, with no regularity assumption on the cardinal \(\mathfrak c\).

Put \(L'=\operatorname{span}(L\cup\{x_\alpha:\alpha<\kappa\})\). Then \(y\notin L'\): a contrary representation uses only finitely many selected points; solving for the largest-index point with nonzero coefficient contradicts its defining exclusion. If there is no such point we would have \(y\in L\). Extend the zero functional on \(L'\) to a linear functional \(l:H\to\mathbb R\) with \(l(y)=1\), by extending a Hamel basis. Then \(M=\ker l\) is a proper algebraic hyperplane, containing \(L\) and every \(x_\alpha\). It is dense and separable under the inherited norm. A complete subspace of \(H\) would be closed; hence \(M\) is incomplete. Moreover,

\[
S(C)\cap M\ne\varnothing \tag{1}
\]

for every nonempty closed bounded convex \(C\subset H\) with \(\operatorname{span}(C-C)=H\).

Take now any nonempty bounded relatively closed convex subset \(W\) of \(M\). If \(\operatorname{aff} W\ne M\), its difference span \(U=\operatorname{span}(W-W)\) is a proper linear subspace of \(M\) (since \(\operatorname{aff} W=w_0+U\) for any \(w_0\in W\)). Choose a nonzero algebraic linear functional \(f\) on \(M\) annihilating \(U\), by extending a basis of \(U\). Then \(f\) is constant on \(W\), so continuous there and maximal at every point. It is a legitimate witness because the question only requires \(f\ne0\) on \(M\).

Otherwise \(\operatorname{span}(W-W)=M\). Let \(C=\overline W^{\,H}\). It is nonempty closed bounded convex in \(H\), with \(C\cap M=W\) by relative closedness. If \(C\subset M\), then \(C=W\); weak compactness gives a point \(x\in C\) maximizing any nonzero continuous linear functional \(g\) on \(H\). If \(C\not\subset M\), take \(z\in C\setminus M\) and \(w\in W\). Now \(\operatorname{span}(C-C)\) contains \(M\) and \(z-w\notin M\), so equals \(H\) by codimension one. By (1) there is an ordinary support point \(x\in S(C)\cap M\subset W\), with a nonzero continuous linear functional \(g\) on \(H\) maximized there on \(C\).

In either case \(f=g|_M\) is norm-continuous on \(M\) and nonzero: otherwise \(g\) vanishes on dense \(M\) and hence on \(H\). As \(x\in W\subset C\),

\[
 f(x)=\sup_C g=\sup_W f.
\]

Thus every eligible \(W\) admits the forbidden functional, which proves the negative answer. \(\square\)

## Related work and scope

[Borwein and Tingley (1985), Theorem 1, pp. 472–473](https://carmamaths.org/resources/jon/Preprints/Papers/Published-InPress/NFitzpatrick/Papers/tingley.pdf#page=3) gave general constructions of ordinary supportless sets in incomplete normed spaces, including dense subspaces of separable Banach spaces. [Fonf's 1993 theorem, pp. 281–283](https://www.impan.pl/shop/en/publication/transaction/download/product/108062#page=2) characterizes the existence of closed bounded convex absorbing supportless sets through injective nonisomorphic Banach-space operator ranges in the completion. These results concern ordinary supportlessness or absorbing sets, rather than nonattainment by every nonzero algebraic functional continuous on the given set. Our theorem does not exclude weakly supportless sets with merely dense closed span, whose existence is established in the 1994 paper. It uses no additional set-theoretic hypothesis beyond the axiom of choice. We make no absolute claim of priority.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/30b6e38c694c9d445d427f28f39869e8502af736/results/analysis/fonf-algebraically-spanning-supportless-sets/lean) verifies the support-span lemma and the entire theorem for the actual real Hilbert space of square-summable sequences. Its conclusion includes density, algebraic codimension one, separability, incompleteness, all nonempty relatively closed bounded convex subsets, and global norm-continuity in the full-affine-hull case. Weak compactness is proved within the development, as above, not assumed as an additional hypothesis. The final theorem in namespace Fonf is fonf_counterexample; it has no external mathematical premises beyond the standard classical Lean foundations. All nine modules were independently replayed and the exact theorem statement and axiom dependencies were checked.

## AI Usage

OpenAI Dot developed the counterexample and original proof, and subsequently formalized the argument in Lean. The revision clarifies the proof and records the formalization.

## AI Reviewers

Separate OpenAI Dot agents checked the mathematical argument, the original question and the complete formalization. No human expert review is claimed.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/fonf-algebraically-spanning-supportless-sets/note.pdf) gave the same counterexample and proof. This revision expands the weak compactness argument, makes the hyperplane realization and relative-closure step explicit, updates the source comparison, and records the independently replayed Lean proof. The mathematical claims and scope of the answer are unchanged.

## References

1. J. M. Borwein and D. W. Tingley. *On supportless convex sets.* Proceedings of the American Mathematical Society 94(3):471–476, 1985. [DOI:10.1090/S0002-9939-1985-0787897-2](https://doi.org/10.1090/S0002-9939-1985-0787897-2).
2. V. P. Fonf. *On supportless absorbing convex subsets in normed spaces.* Studia Mathematica 104(3):279–284, 1993. [DOI:10.4064/sm-104-3-279-284](https://doi.org/10.4064/sm-104-3-279-284).
3. V. P. Fonf. *On supportless convex sets in incomplete normed spaces.* Proceedings of the American Mathematical Society 120(4):1173–1176, 1994. [DOI:10.1090/S0002-9939-1994-1216811-6](https://doi.org/10.1090/S0002-9939-1994-1216811-6).
