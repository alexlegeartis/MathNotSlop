# A reflexive space with property (G) and no normal structure (2014)

Note 2041. First published 27 December 2026; revised 2 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We prove that property (G) does not imply normal structure in reflexive Banach spaces, answering a question of Maluta and Papini (2014) and two linked questions about diametral sets. Our equivalent norm on $\ell_2$ has absolute Jung constant strictly below two, yet self-Jung constant two, and contains a nontrivial diametral set. The uniform separation of the two constants alone is known for a different reflexive space with normal structure; here the same space also fails normal structure.

For a nonempty bounded set $A$ in a Banach space, write $\delta(A)$ for its diameter and $r(A,B)=\inf_{c\in B}\sup_{a\in A}\|a-c\|$. For $\delta(A)>0$, property (G) requires $r(A,X)<\delta(A)$; normal structure instead requires $r(A,\overline{\operatorname{conv}}A)<\delta(A)$. A nontrivial bounded closed convex set $C$ is diametral when every $c\in C$ has farthest-distance supremum $\delta(C)$; it is diametrically complete when no external point can be added without increasing its diameter. Define $J(X)$ and $J_{\rm self}(X)$ by the supremum of twice the absolute and self radii, respectively, over sets of diameter one.

In their 11 November 2014 report QDD188 (published in 2015), Maluta and Papini [6] ask whether property (G) implies normal structure in reflexive spaces ([Question 4.1, p. 12 of the report](https://www.mate.polimi.it/biblioteca/add/quaderni/qdd188.pdf#page=13)), whether every maximal diametral set is complete, and whether a space admitting diametral sets admits any complete diametral set (Main Question 3.2 and Question 3.3, p. 7). We refute all three by the same norm.

**Theorem 1.** There is a real Banach space $X$ isomorphic to $\ell_2$ with

$$
 J(X)<2=J_{\rm self}(X).
$$

It has property (G) but lacks normal structure; it has maximal diametral sets, but no nontrivial diametrically complete diametral set.

**Proof.** ## The norm and a diametral set
We use a Hilbert space $H$ with an infinite orthonormal family $(e_i)_{i\in I}$; the final example takes $H=\ell_2(\mathbb N)$, with its coordinate unit vectors. Put $w_j=2^{-j}$ for $j=0,1,\ldots$. For an injective ordered finite list $u=(i_0,\ldots,i_{k-1})$, let $F_u(x)=\sum_{j<k}w_j\langle x,e_{i_j}\rangle$; include the empty list and put $W(x)=\sup_u F_u(x)$. Define a norm on $X=H\oplus\mathbb R$ by

$$
N(x,t)=\max\{\|x\|/2,\ |t|,\ W(x)-t,\ W(-x)+t\}.\tag{1}
$$

Each $F_u$ is linear, $\sum_{j<k}w_j\le2$, and each coordinate is bounded by $\|x\|$, so $0\le W(x)\le2\|x\|$. Consequently $W$ is subadditive and positively homogeneous. Formula (1) is symmetric under $(x,t)\mapsto(-x,-t)$, is subadditive and homogeneous, and vanishes only at zero. Relative to the maximum product norm $M(x,t)=\max(\|x\|,|t|)$, we have $M/2\le N\le3M$. Thus completeness and reflexivity follow from its equivalence to the Hilbert product norm. Equivalent norms have the same continuous linear functionals and weak topology; reflexivity is invariant under the induced Banach-space and dual isomorphisms. For $H=\ell_2(\mathbb N)$, the ordinary coordinate insertion $(x,t)\mapsto(t,x_0,x_1,\ldots)$ is a bounded linear isomorphism with bounded inverse by these estimates.

Write $p_i=(e_i,0)$. For different indices $i,j$, each sign of $e_i-e_j$ has only one positive coordinate, of size one. This proves $W(\pm(e_i-e_j))=1$, and $N(p_i-p_j)=1$. Likewise $W(e_i)=1$, $W(-e_i)=0$, and $N(p_i)=1$. Let $C_0$ be the closed convex hull of all $p_i$. It lies in the hyperplane of scalar coordinate zero and has diameter one: a closed ball of $N$ is convex, hence pairwise distance bounds extend to the closed convex hull by holding first one and then the other point fixed. For $(x,0)\in C_0$, the one-entry coordinate test gives

$$
N(p_i-(x,0))\ge1-\langle x,e_i\rangle.
$$

By Bessel, the coordinates of a fixed vector tend to zero outside finite subsets of $I$. Thus every point of $C_0$ has farthest-distance supremum one, proving $J_{\rm self}(X)=2$ (the opposite bound holds for every set by centering at any member). In contrast $N(p_i-(0,-1/2))=1/2$, and convexity and continuity extend this bound to $C_0$. For $I=\mathbb N$, the unit vectors converge weakly to zero in the equivalent norm; their distances to zero and to $(0,-1/2)$ are respectively one and one half. This explains why the non-strict Opial hypothesis in [6, Theorem 3.5] is not satisfied.

## A strict absolute center for every bounded set

We prove this for *any* Hilbert space and infinite orthonormal family in (1). In a Hilbert space times $\mathbb R$, every closed bounded convex set is weakly compact, by the reflexivity criterion and weak closedness of closed convex sets [2, Theorems 3.7, 3.17 and Corollary 3.22, p. 71]. The weak topology on this product is the ordinary weak topology in the Hilbert component and the ordinary topology in the scalar component.

Suppose a nonempty closed convex set $C$ has pairwise $N$-distance at most $D>0$, but there is no center in the whole space with distances uniformly less than $D$. (The same hypothesis for an arbitrary set would hold for its closed convex hull, so treating closed convex sets suffices.) We write $L_u(x,t)=F_u(x)-t$. Both signs of $L_u$ are bounded above by $N$.

First find $c_0\in C$ at which both the Hilbert and scalar terms in (1) have uniform slack. The Hilbert projections of $C$ have pairwise distance at most $2D$. If they are not all identical, pick two different ones and take their midpoint. The parallelogram identity says that the squared distance to this midpoint from every projected point is at most $(2D)^2$ minus one fourth of the squared distance between the two chosen projections. This gives a uniform strict improvement over $2D$. If all projections coincide there is nothing to improve. Apply the same argument to the scalar coordinate, with diameter bound $D$. The midpoint of the two resulting centers in $C$ retains half of each improvement.

At a center $c\in C$ where both of these terms have uniform slack, *both* signed coordinate suprema must be $D$. Indeed, if one sign has uniform slack, shift the scalar coordinate of $c$ a sufficiently small amount in the direction that decreases the opposite sign. The sign with slack increases by at most that amount, and the scalar and Hilbert bounds are still strict. This contradicts the assumed absence of a strict absolute center. For an arbitrary $c\in C$, apply this observation at the midpoint of $c$ and $c_0$. A fixed signed coordinate functional is linear, and all its differences between points of $C$ are at most $D$. Hence if it is greater than $D-\epsilon/2$ at the midpoint difference, it is greater than $D-\epsilon$ at the difference from $c$. For either sign $s\in\{1,-1\}$, any $c\in C$ and $\epsilon>0$, we therefore have a witness $a\in C,u$ with

$$
s L_u(a-c)>D-\epsilon.\tag{2}
$$

A useful consequence is that the same signed witness can be made nearly sharp at any finite collection of test centers. For a nonempty finite set $S\subset C$, apply (2) to its average center with tolerance $\epsilon/|S|$. Each of the $|S|$ signed differences is at most $D$, so if their average exceeds $D-\epsilon/|S|$, each difference must exceed $D-\epsilon$. For empty $S$ take any point of $C$ and the empty list. In particular for every finite subset $S\subset C$ and integer $n\ge0$, choose a negative witness $b_{S,n}\in C$, finite list $u_{S,n}$ such that

$$
-L_{u_{S,n}}(b_{S,n}-c)>D-1/(n+1)\quad(c\in S).\tag{3}
$$

Index these by finite-set inclusion and increasing $n$. The net is bounded in the original product norm, by (1). Weak compactness of $C$ gives a cluster point $b\in C$ and a finer nontrivial filter along which $b_j$ converges weakly to $b$; equivalently, refine the net's tail filter with neighborhoods of the cluster point. Along this filter (3) remains nearly sharp at every fixed $c\in C$, especially at $b$. The scalar coordinates converge, so eventually

$$
-F_{u_j}(x_{b_j}-x_b)>D/2.
$$

Since the weights sum to at most two, at least one of the selected coordinates satisfies

$$
\langle x_{b_j}-x_b,e_{k_j}\rangle\le-\eta,\qquad \eta=D/4.
$$

Choose such a coordinate whenever the inequality holds, and choose an arbitrary one elsewhere. For each fixed index $i$, weak convergence implies that eventually $k_j\neq i$. Thus $k_j$ escapes every finite subset of $I$, and every fixed Hilbert vector has its $k_j$-coordinate tend to zero by Bessel's inequality.

We now fix a positive witness that will be impossible to reconcile with these negative witnesses. Choose $R=1025$, so that $R(\eta/4)^2>(2D)^2$. Take $\epsilon=w_R\eta/32$. By (2) at $b$ there exist $a\in C$ and an ordered list $u$ for the positive sign with $L_u(a-b)>D-\epsilon$. If necessary extend the list to at least $R$ entries without losing the strict lower bound. At each extension, the unused coordinates of $x_a-x_b$ can be chosen arbitrarily small in absolute value (Bessel), and the next weight is at most one; choose a coordinate small enough compared with the current strict margin. This explains why an ordered list of arbitrary finite length is used.

Keep the resulting list $v$ and $a$ fixed. The Hilbert norm of $x_a-x_b$ is at most $2D$. Bessel therefore guarantees a rank $r<R$ with $|\langle x_a-x_b,e_{v_r}\rangle|<\eta/4$. On a common filter-large set, $k_j$ is outside the list, the coordinate at $v_r$ of $x_{b_j}-x_b$ has absolute value less than $\eta/4$, the coordinate at $k_j$ of $x_a-x_b$ has absolute value less than $\eta/8$, and $L_v(a-b_j)>D-3\epsilon$ (the functional is weakly continuous). For any such $j$, the old coordinate at rank $r$ in $x_a-x_{b_j}$ is at most $\eta/2$, and the fresh coordinate $k_j$ is at least $7\eta/8$. Replacing rank $r$ by $k_j$ preserves injectivity and increases $L_v(a-b_j)$ by at least $3w_r\eta/8$. Because $w_r\ge w_R$ and $3\epsilon<w_R\eta/4$, the new functional exceeds $D$, contradicting the pairwise distance bound. This proves strictness of the absolute radius. It uses no separability assumption.

## Uniform strictness

Ordinary strictness does not yet bound the supremum of all radius-to-diameter ratios away from one. For context, the equality of the finite and unrestricted Jung constants in dual spaces is classical [1, Proposition 2.1(a), p. 5], and Castillo and Papini [3, Proposition 2.2 and Theorem 2.3] relate the finite Jung constant to ultrapowers. Their notation $J_s$ denotes the *separable* Jung constant, not the self-Jung constant used here. We give the direct argument for our particular norm, including the coordinate identification in the ultrapower. To obtain a uniform bound, suppose no uniform $r<1$ exists for sets of diameter at most one. For each $n$ we can then choose a nonempty set $A_n$ with distances at most one and with no center of radius $1-1/(n+1)$. Choose $o_n\in A_n$ and translate $A_n$ by $-o_n$; (1) bounds all translated points in the product Hilbert norm.

Let $\mathcal U$ be a nonprincipal ultrafilter on $\mathbb N$. The ordinary Hilbert ultrapower $K=H^{\mathcal U}$ is a Hilbert space, with quotient map $x\mapsto[x_n]$ on bounded sequences, pointwise vector operations, norm $\lim_\mathcal U\|x_n\|$, and inner product $\lim_\mathcal U\langle x_n,y_n\rangle$. These facts are classical [4, Ch. 10 and §19.1, Corollary 19.3] (p. 614 of the [author manuscript](https://www.math.ucdavis.edu/ kapovich/EPR/ggt.pdf#page=635)) (inner products follow from real polarization); only this standard Hilbert-space representation is used as an external input in this ultrapower step. The preceding strict-center argument also uses weak compactness. Every element has a bounded representative. Scalars have ordinary real ultralimits. Form the orthonormal family indexed by the distinct points $[e_{i_n}]$ of $K$. Two coordinate sequences give the same point precisely when their indices agree on a set in $\mathcal U$; otherwise their inner product is zero. This family is infinite, since constant sequences produce all standard coordinate vectors.

Let $W_K$ be the same weighted ordered-list supremum on that family. For a bounded $(x_n)$ we have

$$
W_K([x_n])=\lim_\mathcal U W_H(x_n).\tag{4}
$$

Indeed, a fixed finite list of distinct coordinate classes has representatives simultaneously distinct on a filter-large set. The finite sum converges to the corresponding sum in $K$, and each ordinary sum is bounded by $W_H(x_n)$; this proves the inequality $\le$. Conversely truncate the lists after $q$ ranks. If $\|x_n\|\le M$, the omitted weighted contribution is at most $2M w_q$, uniformly in $n$. Every shorter near-optimal list can be padded to length $q$ with arbitrarily small loss by the same argument used above. If the right side of (4) exceeded the left, choose $s$ strictly between them and choose $q$ with $s+2Mw_q$ smaller than the right side. On a filter-large set choose length-$q$ lists of value greater than $s$; on the remaining indices use arbitrary length-$q$ lists. They induce $q$ distinct coordinate classes, and their sum in $K$ is at least $s$, a contradiction. This proves (4).

It follows that the norm (1) is preserved under taking these ultralimits, using the Hilbert norm, both $W$ signs and the real scalar ultralimit. In $K\oplus\mathbb R$, take the set $A^*$ of pairs represented by choices $a_n-o_n$, $a_n\in A_n$. Its diameter is at most one, since ultralimits preserve the pairwise bound. Every center in this product has a bounded representing sequence $p_n$ (choose a Hilbert representative and take the scalar coordinate constant). For each $n$ choose $a_n\in A_n$ with $N(a_n-o_n-p_n)>1-1/(n+1)$, possible by the choice of $A_n$. The resulting point of $A^*$ has distance at least one from the center. This contradicts the strict-center property just proved, now on $K$ with its infinite orthonormal family. Therefore a uniform $r<1$ exists; $J(X)\le2r<2$.

## Answer to the linked questions

There is no nontrivial complete diametral set in $X$: a strict absolute center of a diameter-$D$ set belongs to it if it is diametrically complete, since adjoining the center cannot enlarge the diameter. But a diametral set has no such internal center. The set $C_0$ is diametral; extend it to a maximal diametral set of the same diameter. For Zorn's lemma, the closure of the union of a nonempty chain of such sets is convex, retains the diameter bound, and is still diametral by continuity of the farthest-distance function. It cannot be complete. This gives negative answers to [6, Questions 3.2, 3.3, 4.1], and agrees with the implications of Theorem 3.4. The construction also exhibits a strict Jung gap for this same space. $\square$

## Related work

The nonreflexive example $\ell_\infty$ and the non-strict Opial positive result were already known [6, 5]. The 2019 follow-up by Maluta and Yost [7, §3, Questions 3.1–3.2] reprises the original questions, while proving existence of constant-width sets with empty interior in a different renorming; that result does not supply a space having (G). He, Martini and Wu [5, Propositions 67–69] survey the original equivalences and Opial criterion. The uniform converse alone should not be confused with the remaining nonuniform question: [3, §5, final question] explicitly gives the corrected value $J((\sum_n\ell_\infty^n)_2)=\sqrt2$ (Amir [1, Example 2.15(b), p. 14] had printed $1$), while [6, §4, p. 12 of the report] already records self-Jung constant two for that space (Baillon) and notes that it *has* normal structure. Thus the uniform separation for a reflexive space is already attained by a different example; we do not claim firstness for that separation. The present construction uses an infinite decaying ordered-coordinate test and a scalar-coordinate shift to produce a space without normal structure even qualitatively, and proves the strict Jung gap for that space.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/a6a05983ebe70edcdce66b34c4ee7583ac9fce30/results/analysis-and-dynamical-systems/maluta-papini-reflexive-property-g-without-normal-structure/lean) verifies the actual equivalent norm on the Hilbert product, its homogeneity and two-sided bounds, the genuine radius and Jung suprema, weak-cluster and coordinate-replacement argument, exact norm preservation in the Hilbert ultrapower, complete/maximal diametral-set assertions and the common strict radius bound. Two established inputs are explicit theorem parameters: weak compactness of bounded closed convex sets in a Hilbert product [2, Corollary 3.22], and the ordinary Hilbert ultrapower representation [4, Corollary 19.3]. These do not assert the coordinate test transfer, which is proved. Completeness, reflexivity and the isomorphism to $\ell_2$ use the elementary norm comparison and coordinate insertion explained in the paper rather than a separate Lean isomorphism or reflexivity theorem. All sixteen accepted modules were independently replayed successfully; the forty-three named Main axiom reports use only standard Lean axioms. The established inputs are not re-proved in Lean.

## AI Usage

OpenAI Dot developed the norm, the weak-cluster and ultrapower arguments, and implemented the Lean proof.

## AI Reviewers

Separate OpenAI Dot review checked sources, mathematics, exact formal scope and independent replay.

## Revision history

The present version replaces dense-barycenter arguments with finite-test nets, and gives a direct coordinate identification in an ordinary Hilbert ultrapower. It uses the elementary bound $W(x)\le2\|x\|$ rather than the sharper auxiliary estimate in the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/maluta-papini-reflexive-property-g-without-normal-structure/note.pdf), while preserving its qualitative conclusion and strict Jung gap. Earlier results separating the uniform constants are credited explicitly.

## References

[1] D. Amir. On Jung’s constant and related constants in normed linear spaces. *Pacific Journal of Mathematics*, 118(1):1–15, 1985.
[DOI 10.2140/pjm.1985.118.1](https://doi.org/10.2140/pjm.1985.118.1)

[2] Haim Brezis. *Functional Analysis, Sobolev Spaces and Partial Differential Equations*. Universitext, Springer, 2011.
[DOI 10.1007/978-0-387-70914-7](https://doi.org/10.1007/978-0-387-70914-7)

[3] J. M. F. Castillo and Pier Luigi Papini. The finite Jung constant in Banach spaces. *Banach Journal of Mathematical Analysis*, 18:32, 2024.
[DOI 10.1007/s43037-024-00341-1](https://doi.org/10.1007/s43037-024-00341-1)

[4] Cornelia Druţu and Michael Kapovich. *Geometric Group Theory*. Colloquium Publications 63, American Mathematical Society, 2018.
[DOI 10.1090/coll/063](https://doi.org/10.1090/coll/063)

[5] Chan He, Horst Martini and Senlin Wu. Complete sets in normed linear spaces. *Banach Journal of Mathematical Analysis*, 17:45, 2023.
[DOI 10.1007/s43037-023-00266-1](https://doi.org/10.1007/s43037-023-00266-1)

[6] Elisabetta Maluta and Pier Luigi Papini. Diametrically complete sets and normal structure. *Journal of Mathematical Analysis and Applications*, 424(2):1335–1347, 2015. Earlier report QDD188, 11 November 2014.
[DOI 10.1016/j.jmaa.2014.12.004](https://doi.org/10.1016/j.jmaa.2014.12.004)

[7] Elisabetta Maluta and David Yost. Thin sets of constant width. *Journal of Mathematical Analysis and Applications*, 469:1080–1087, 2019.
[DOI 10.1016/j.jmaa.2018.09.053](https://doi.org/10.1016/j.jmaa.2018.09.053)
