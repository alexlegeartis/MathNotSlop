# Dimensions of skew-Hermitian Lie algebras in five-dimensional real Banach spaces (2006)

## The question

For a real Banach space \(X\), let \(\mathcal L(X)\) denote the bounded linear operators on \(X\), and define the numerical radius by
\[
 v(A)=\sup\{|x^*(Ax)|:\|x\|=\|x^*\|=1,\ x^*(x)=1\}, \qquad A\in\mathcal L(X).
\]
Here \(x\in X\) and \(x^*\in X^*\), its continuous dual. The space of skew-Hermitian operators is \(Z(X)=\{A\in\mathcal L(X):v(A)=0\}\).
[Kadets, Martín and Payá (2006), Problem 28, p. 170](https://dmle.icmat.es/pdf/RACSAM_2006_100_01-02_11.pdf#page=16) ask:

> What are the possible values for the dimension of \(Z(X)\) when \(X\) is a \(5\)-dimensional real Banach space?

See also the [original preprint, p. 16](https://arxiv.org/pdf/math/0605781v1#page=16). Martín repeats the question in his [2009 lecture notes, Problem 1.3.7, p. 20](https://www.ncmath.org/sites/default/files/2009-34-atmw-lecturenotes2.pdf#page=20).

**Theorem.** As \(X\) ranges over five-dimensional real Banach spaces, the set of possible values is
\[
 \bigl\{\dim_{\mathbb R} Z(X)\bigr\}=\{0,1,2,3,4,6,10\}.
\]

## Excluding dimension five

Let \(G\) be the group of surjective linear isometries of \(X\). It is compact: its elements have operator norm one, and any matrix limit of isometries is norm-preserving and hence remains an isometry. By the closed subgroup theorem, \(G\) is a Lie group. Write \(G^0\) for its identity component.

The standard identification of \(Z(X)\) with the Lie algebra of \(G\) is recorded in the original paper, p. 169, with reference to [Rosenthal (1985)](https://doi.org/10.1007/BFb0074702). Indeed \(A\in Z(X)\) precisely when \(\exp(tA)\) is an isometry for every real \(t\). The identity component has the same Lie algebra even when \(G\) is disconnected; hence \(\dim_{\mathbb R} Z(X)=\dim G^0\).

Average an inner product over \(G\). With respect to the resulting invariant inner product, \(G^0\) is a subgroup of \(\mathrm{SO}(5)\). A torus in \(\mathrm{SO}(5)\) acts by rotations on at most two mutually orthogonal two-dimensional planes, so its rank \(r\), the dimension of a maximal torus, is at most two.

For any compact connected Lie group, the dimension of the group has the same parity as the rank. The zero-weight space of the complexified Lie algebra under the maximal torus is the complexification of the torus Lie algebra, and nonzero weights contribute in opposite pairs of equal dimensions. Thus \(\dim G^0=5\) would force \(r=1\). The classical rank-one classification of compact connected Lie groups gives only \(\mathrm{U}(1),\mathrm{SU}(2),\mathrm{SO}(3)\), of dimensions \(1,3,3\) respectively; see [Nelson (2019), Corollary 6.34](https://metaphor.ethz.ch/x/2019/fs/401-3226-01L/ex/notes-repn.pdf#page=90). This excludes five.

The original authors already recorded \(\dim Z(X)\le10\) and ruled out dimensions \(7,8,9\) by [Rosenthal (1985), Theorem 3.2](https://doi.org/10.1007/BFb0074702). Only \(0,1,2,3,4,6,10\) remain.

## Realizing the remaining dimensions

For positive integers \(d_i\) summing to five, take
\[
 X=\bigoplus_{i=1}^{s}{}_{\ell_1}\mathbb R^{d_i}, \qquad
 \|(x_i)_{i=1}^s\|=\sum_{i=1}^s\|x_i\|_2.
\]
We have
\[
 Z(X)=\bigoplus_i\mathfrak{so}(d_i),\qquad \dim_{\mathbb R}Z(X)=\sum_i\binom{d_i}{2},
\]
where \(\mathfrak{so}(d_i)\) denotes the space of real skew-symmetric \(d_i\)-by-\(d_i\) matrices. This is a special case of the known structure of skew-Hermitian operators on non-Euclidean absolute sums due to [Payá-Albert (1982), Lemma 5](https://doi.org/10.1093/qmath/33.3.357), as stated in [Kim–Lee–Martín–Merí (2016 preprint), Lemma 2.10](https://arxiv.org/pdf/1604.06198v1#page=4), [published 2020](https://doi.org/10.1017/prm.2018.75); see also [Rosenthal (1986), Theorem 3.8 and Corollary 3.11](https://doi.org/10.2140/pjm.1986.124.417).

For completeness, the geometry of this unit ball gives another direct proof. Its extreme points are exactly the embedded Euclidean unit spheres in the individual blocks. A unit vector having more than one nonzero block is a nontrivial convex combination of normalized vectors in those blocks. Conversely, in a convex decomposition of a unit vector supported in one block, equality in the triangle inequality forces both summands to lie in that block, and strict convexity of the Euclidean ball gives equality of the summands. Distinct block spheres are separated from one another. Each sphere of dimension at least one is a connected component of the extreme-point set, and each sphere in a one-dimensional block consists of two singleton components.

An isometry preserves extreme points; an element of \(G^0\) preserves each of these components, since the orbit of any point under a connected group is connected. Hence each block is invariant under \(G^0\), with an orthogonal action of determinant one. Conversely, every product of rotations in the blocks is an isometry in \(G^0\). Thus \(G^0=\prod_i\mathrm{SO}(d_i)\), with \(\mathrm{SO}(1)\) the trivial group, yielding the same formula.

The partitions \(1+1+1+1+1,\ 2+1+1+1,\ 2+2+1,\ 3+1+1,\ 3+2,\ 4+1,\ 5\) give dimensions \(0,1,2,3,4,6,10\), respectively. This proves the theorem.

## Related Work

The Lie-algebra formulation and gap above dimension six are explicitly recorded by the question's authors. The block realizations follow from earlier work of Payá-Albert (1982) and Rosenthal (1986), whose Theorem 3.8 (pp. 452–453) and Corollary 3.11 (p. 455) give broader Lie-algebra descriptions. The contribution here is the missing dimension-five exclusion and its application to the exact five-dimensional question. It relies on classical compact Lie group theory rather than a new structural classification. The general-dimensional Problem 27 is not addressed.

## AI Usage

OpenAI Dot developed the argument and prepared the note.

## AI Reviewers

A separate OpenAI Dot agent independently checked the mathematical argument, the exact original question and the related literature. No human or Lean verification is claimed.
