# The Gromov–Hausdorff Space of Finite Metric Spaces (2007)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 906

Alexey Kravatskiy

Research led by OpenAI Dot

First published 23 December 2026; revised 31 December 2026.

## Abstract

We prove that the space of isometry classes of all nonempty finite metric spaces, with the Gromov–Hausdorff topology, is homeomorphic to the space of finitely supported sequences in real Hilbert space, answering Banakh, Cauty and Zarichnyi's Question 1063 (2007). To verify the topological recognition criterion, we prove local contractibility and attach finite metric factors whose cardinalities and distances encode parameters. The factors shrink continuously to a point along a prescribed closed subset where the original map must be preserved.

## The question

Banakh, Cauty and Zarichnyi ([Question 1063](https://doi.org/10.1016/B978-044452208-5/50056-9)) ask:

> "Is the subspace of the Gromov-Hausdorff hyperspace consisting of all finite metric spaces homeomorphic to $\sigma$?"
>
> [Banakh, Cauty and Zarichnyi, Question 1063 (2007), author manuscript p. 20.](https://doi.org/10.1016/B978-044452208-5/50056-9)

We use the convention specified by Shabat and Zarichnyi ([p. 112](https://orbilu.uni.lu/bitstream/10993/14164/1/TM18-2008.pdf#page=118)): the finite-support Hilbert model 

$$
\ell_2^f=\{x\in\ell_2(\mathbb N;\mathbb R):x_i=0
\text{ for all but finitely many }i\},
$$

with the inherited norm topology, not the direct-limit topology on the same underlying set. Write $\mathcal F$ for the space of isometry classes of nonempty finite metric spaces with its Gromov–Hausdorff metric.

**Theorem 1.** The space $\mathcal F$ is homeomorphic to $\ell_2^f$.

We apply the criterion of Mogilski ([Mogilski](https://doi.org/10.1090/S0002-9939-1984-0749902-8)), in the formulation of Koshino ([Theorem 2.2, pp. 57–58](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1987-09.pdf)): a strongly countable-dimensional, $\sigma$-compact separable metric absolute retract is homeomorphic to $\ell_2^f$ provided it is strongly universal for finite-dimensional compacta and its finite-dimensional compact subsets are strong $Z$-sets. The latter properties ask for approximations that avoid compact sets and for embeddings that preserve a prescribed closed subset. The essential construction is a small finite metric factor whose size and distances are recognizable intrinsically in a product.

## Correspondences and compact strata

For finite nonempty pseudometric arrays $X$ and $Y$, a correspondence $R$ is a subset of $X\times Y$ projecting onto both factors. Its distortion is the maximum of 

$$
|d_X(x,x')-d_Y(y,y')|,\qquad (x,y),(x',y')\in R.
$$

We use the classical identity 

$$
d_{\rm GH}(X,Y)=\tfrac12\min_R\operatorname{dis}R. \tag{1}
$$

Here pseudometrics represent their zero-distance quotients. The minimum exists because there are only finitely many correspondences. Formula (1) is the classical correspondence characterization of the Gromov–Hausdorff metric, in the form recalled by Ishiki ([Theorem 2.3, p. 11](https://arxiv.org/abs/2609.09639v6)), where it is attributed to Kalton and Ostrovskii.

For completeness, the expression on the right of (1) is a pseudometric on the space of finite labeled arrays: the diagonal has distortion zero, reversing a correspondence preserves distortion, and composing two correspondences adds at most their distortions. Quotienting by zero distance gives a metric space. Every array has a finite metric quotient, and two separating arrays at distance zero have a distance-preserving bijection. Thus this is exactly the finite Gromov–Hausdorff space, not a different topology on the arrays.

For $n,m\ge1$, let $A_{n,m}$ consist of all $n$-point labeled arrays of diameter at most $m$ and separation at least $1/m$ between distinct points. The metric conditions and these inequalities define a closed subset of a finite cube. The map $q:A_{n,m}\to\mathcal F$ is continuous, since matching labels bounds the distance by half the maximum discrepancy. Its range $F_{n,m}$ is compact, and therefore closed in the metric space $\mathcal F$. These ranges exhaust $\mathcal F$.

Nakajima, Yamauchi and Zava ([Theorem A and Corollary 3.9, arXiv v1](https://arxiv.org/abs/2502.11615v1)) (Corollary 3.10 in the [accepted manuscript](https://www.mathsoc.jp/publication/JMSJ/pdf/JMSJ9677.pdf#page=13)) already obtained the exact dimension of the at-most-$n$ subspace and strong countable-dimensionality of the finite space. We give a direct finite-cube embedding of each compact range, suitable for the recognition criterion. Enumerate the ordered pairs of vertices by $0,\ldots,D-1$, where $D=n^2$. For an array $a$ and permutation $\pi$ of its vertices, let $p_{a,\pi}(z)$ be the polynomial whose coefficients in this order are the entries of the relabeled array. Define 

$$
L_a(j)=\min_{\pi\in S_n} p_{a,\pi}(j),
\qquad 0\le j\le D(n!)^2.
$$

These nonnegative real functions are continuous and constant on permutation orbits. If $a,b$ lie in different orbits, all $(n!)^2$ polynomials $p_{a,\pi}-p_{b,\rho}$ are nonzero. Their product is nonzero and has degree at most $D(n!)^2$. Equality of every $L_a(j)$ and $L_b(j)$ would make each of the $D(n!)^2+1$ distinct sample points a root of that product: choose permutations attaining the two minima at each sample. This is impossible. The finite tuple with entries $L_a(j)/(1+L_a(j))$ consequently separates the orbits. As the continuous surjection $q$ from a compact space to a Hausdorff space is a quotient map, the tuple descends continuously to $F_{n,m}$ and embeds it in a finite cube.

Thus $\mathcal F$ is a countable union of closed finite-dimensional compact subsets, and hence is strongly countable-dimensional and $\sigma$-compact. Each compact metric stratum is separable, so their countable union is separable as well. We use the standard characterization of finite-dimensional compact metrizable spaces by embeddability in finite cubes (Menger–Nöbeling; Munkres ([§50, Theorem 50.5 and preceding dimension bound](https://math.ucr.edu/~res/math205B-2018/Munkres%20-%20Topology.pdf#page=322))).

## Local contractions and the absolute retract property

For a fixed finite metric $A$, choose $r>0$ so that $5r$ is smaller than every positive difference between two realized distance values of $A$, including zero as a realized value. This restriction is vacuous for the one-point space. Consider $Y\in B(A,r)$. A correspondence of distortion $<2r$ to $A$ gives a surjection $\pi_Y:Y\to A$: for any two partners of a single point the distance in $A$ is $<2r$, so it must be zero. Put $p_Y=\pi_Y^*d_A$.

For nearby $Y,W$ with $d_{\rm GH}(Y,W)\le r/2$, choose an optimal correspondence between them, of distortion at most $r$. For two matched pairs the distance values obtained using the two labels differ by at most $2r+r+2r=5r$. The choice of $r$ forces those two values to agree. In particular, applying the comparison to $Y=W$ with the identity correspondence shows that two choices of label map give the same pullback metric. Consequently, the interpolation 

$$
d_{Y,u}=(1-u)d_Y+u p_Y,\quad 0\le u\le1,
$$

is independent of the labels up to a zero-distance correspondence, and contracts $B(A,r)$ to $A$. It stays in the ball: the label correspondence has distortion at most $(1-u)$ times its original distortion $<2r$. At equal interpolation times, the GH distance between two nearby interpolates is at most $(1-u)d_{\rm GH}(Y,W)$, using an optimal correspondence. For fixed $Y$, changing $u$ to $v$ has GH cost at most $r|u-v|$, by matching the original labels of $Y$. The two estimates prove joint continuity. Quotienting any zero distances at the endpoints is understood. Every sufficiently small ball has such a contraction, so $\mathcal F$ is locally contractible.

Scaling distances gives a joint continuous map $(X,s)\mapsto sX$ for $s\ge0$. Indeed, (1) gives 

$$
d_{\rm GH}(sX,sY)\le s\,d_{\rm GH}(X,Y),
\qquad d_{\rm GH}(sX,tX)\le \tfrac12|s-t|\operatorname{diam}X.
$$

In particular $s=0$ gives the point space $o$, and $\mathcal F$ is contractible.

By Haver ([p. 280](https://doi.org/10.1090/S0002-9939-1973-0331311-X)) (see also Addis and Gresham ([p. 195](https://doi.org/10.4064/fm-101-3-195-205))), a locally contractible metric space which is a countable union of finite-dimensional compacta is an absolute neighborhood retract. We verify the passage to an absolute retract directly. Suppose $\mathcal F$ is embedded as a closed set $B$ in a metric space $Z$. Let $r:U\to\mathcal F$ be a neighborhood retraction onto that copy, where $U\supset B$ is open. If $U=Z$ there is nothing to prove. Otherwise set 

$$
w(z)=\frac{\operatorname{dist}(z,Z\setminus U)}
{\operatorname{dist}(z,Z\setminus U)+\operatorname{dist}(z,B)}.
$$

The denominator is positive everywhere, $w=1$ on $B$ and $w=0$ on $Z\setminus U$. On $U$ define the map 

$$
g(z)=\frac{w(z)}
{1+(1-w(z))d_{\rm GH}(r(z),o)}\,r(z),
$$

where the factor acts by scaling the distances. Outside $U$ put $g(z)=o$. This is the identity on the closed embedded copy under the identification with $\mathcal F$. It is continuous on $U$. Near any point outside $U$, $w(z)\to0$; when $w(z)\le1/2$, the distance $d_{\rm GH}(g(z),o)$ is at most $2w(z)$ by the scaling estimate. Thus it is continuous throughout $Z$ and exhibits the required absolute retract.

## Recognizable finite marker metrics

For a compact set $C\subset\mathcal F$, let $P_C(r)$ be the supremum of the cardinalities of $r$-separated subsets of members of $C$. It is finite for $r>0$ (if $C$ is empty take the bound zero), a standard compact-packing bound also given for the full compact GH space by Ishiki ([Corollary 2.6](https://arxiv.org/abs/2609.09639v6)). Cover $C$ by finitely many GH balls of radius $r/8$ centered at finite spaces. A correspondence of distortion $<r/4$ maps an $r$-separated subset injectively into the corresponding center. In fact, a packing at separation $r$ transports along any correspondence of distortion at most $\delta$ to one at separation $r-\delta$; its images are distinct whenever $r-\delta>0$.

Fix a finite-dimensional compact metric parameter space, embedded in a cube $[0,1]^d$. Set $s_j=2^{-j}$, $j\ge1$, and choose strictly increasing integers $n_j\ge d+2$ such that $n_j>P_C(s_j/4)$. For $a\in[0,1]^d$, define a metric $D_j(a)$ on $n_j$ vertices as follows. On the edge $\{0,k+1\}$, $0\le k<d$, give length 

$$
1+\frac{2(k+1)+a_k}{10(d+1)}.
$$

Give the edge $\{0,d+1\}$ length $1$, and give all remaining edges length $3/2$. Distinct-point distances lie in $[1,3/2]$, so every triangle on three distinct vertices is strict. The encoded lengths belong to pairwise disjoint intervals within $(1,3/2)$. The smallest nonzero distance is one. Therefore even a similarity between two such markers recovers their cardinalities, their positive scales by the smallest distance, and every parameter coordinate by the distinguished intervals.

For $0<t\le1/2$, choose a dyadic band $s_{j+1}\le t\le s_j$. With the sum of factor distances, put 

$$
T(Y,a,t)=Y\times (2t-s_j)D_j(a)\times(s_j-t)D_{j+1}(a),
\qquad T(Y,a,0)=Y. \tag{2}
$$

Zero-scale factors represent point spaces and can be omitted. Both scales are nonnegative, their sum is $t$, and at shared band endpoints formula (2) gives the same product.

For sum products, product correspondences give 

$$
d_{\rm GH}(X\times Y,X'\times Y')\le
d_{\rm GH}(X,X')+d_{\rm GH}(Y,Y').
$$

This and the scaling estimates prove continuity on every closed dyadic band, since each marker varies continuously with its parameter through matching labels. Near positive time only finitely many bands are needed, so their agreement gives continuity there. Moreover projection onto $Y$ has distortion at most $3t/2$, yielding 

$$
d_{\rm GH}(T(Y,a,t),Y)\le 3t/4. \tag{3}
$$

This proves continuity at zero as well.

At each positive time in a band, either the first scale is at least $s_j/2$, or the second is at least $s_{j+1}/2$: if $2t-s_j<s_j/2$, then $t<3s_j/4$ and $s_j-t>s_j/4=s_{j+1}/2$. The corresponding marker fiber has $n_i$ vertices at separation at least $s_i/2$, for $i=j$ or $j+1$; also $s_i\ge t/2$. Such fibers have an intrinsic recognition property.

Join distinct points of a finite metric by an edge if no third point realizes equality in their triangle inequality. In a sum product, an edge can change only one coordinate: if it changes two, the point obtained by changing just one is an intermediate point giving equality. Conversely an edge in one factor remains an edge when all other coordinates are fixed, since a hypothetical intermediate point must have distance zero in those other coordinates. Thus any clique containing two distinct points lies in a single factor fiber. To see the last statement, the two distinct points differ in just one coordinate, and each point adjacent to both must agree with them in all other coordinates. In particular every full strict marker fiber with at least two points is a maximal clique. This description remains valid with one-point factors.

## Strong $Z$-sets and relative universality

Recall that maps are cover-close if their two values at each point belong to a common member of the cover. A closed set is a strong $Z$-set if every open cover admits a cover-close approximation of the identity whose image closure avoids that set. Given an open cover $\mathcal U$, choose a continuous allowance $t(Y)$ with $0<t(Y)\le1/2$ and $B(Y,3t(Y))$ contained in a member of the cover. For example take one tenth of the supremum of all radii at most one whose ball fits in a cover member. It is positive by openness; the unscaled supremum is 1-Lipschitz by the triangle inequality and ball inclusion. Three times the chosen allowance is strictly smaller than the supremum, so the required ball is contained in some cover member even if the supremum is not attained.

To avoid compact $C$, use (2) with a one-point parameter space and the packing bounds for $C$. The map $G(Y)=T(Y,*,t(Y))$ is continuous and cover-close to the identity by (3). Its image closure misses $C$. To prove this directly, fix $c\in C$ and choose $\eta>0$ such that $d_{\rm GH}(y,c)<\eta$ implies $|t(y)-t(c)|<t(c)/2$. Put $\delta=\min(\eta/4,t(c)/4)>0$. If $G(y)$ were within $\delta/16$ of $c$ and $t(y)<\delta$, (3) would give $d_{\rm GH}(y,c)<\eta$, contradicting that allowance estimate. Consequently $t(y)\ge\delta$. A significant marker fiber of $G(y)$ then has $n_i$ vertices separated by $s_i/2$ with $s_i\ge\delta/2$. As $d_{\rm GH}(G(y),c)<\delta/16\le s_i/8$, a correspondence to $c$ would give an $s_i/4$-separated subset there of size $n_i$, contradicting its choice. Thus every compact set, not just finite-dimensional compacta, is a strong $Z$-set.

Finally let $K$ be a finite-dimensional compact metric space (the empty case is immediate), let $B\subset K$ be closed, and let $f:K\to\mathcal F$ be continuous and injective on $B$. Embed $K$ in $[0,1]^d$ and denote the embedding by $a$. Apply the marker construction with $C=f(K)$. Let $t:K\to[0,1/2]$ be continuous, bounded by the cover allowance at $f(x)$, and zero exactly on $B$. For nonempty $B$ take the minimum of that allowance and $\operatorname{dist}(x,B)$; for empty $B$ use the allowance. Define 

$$
g(x)=T(f(x),a(x),t(x)).
$$

It is continuous, cover-close to $f$, and agrees with $f$ on $B$.

Suppose $g(x)=g(y)$ and $t(x)>0$. If $t(y)=0$, the significant marker packing in $g(x)$ would be a packing in the unmarked base $f(y)$, impossible. Otherwise a significant marker fiber of $g(x)$ maps under an isometry to a maximal clique in $g(y)$. It lies in one fiber of the latter product. A base fiber is excluded by the packing bound for $C$. A marker fiber has a complete intrinsic edge graph, so maximality forces the image to be its full fiber. Its metric, even up to similarity, recovers the parameter $a(x)=a(y)$. Hence $x=y$. If both times vanish, injectivity on $B$ gives the same conclusion. Thus $g$ is injective, and compactness of $K$ and the metric target make it an embedding. Its compact image is a strong $Z$-set by the preceding argument. This verifies the relative strong universality in Koshino's definition ([p. 57](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1987-09.pdf)), in fact without needing to assume that $f(B)$ was a $Z$-set.

Mogilski's criterion now applies and proves the claimed homeomorphism.

## Related work

Ishiki ([Theorem 1.1](https://arxiv.org/abs/2609.09639v6)) treats the space of all compact metric spaces (Question 1062); an ambient homeomorphism does not identify the finite subspace. His correspondence estimates in §2.2 include the pseudometric interpolation used in our local contractions. His discrete approximation theorem for the ambient space (§§12--14, Theorem 14.2, Eqs. (14.5)--(14.7)) also attaches small finite equilateral factors with the maximum product metric, choosing their cardinalities by packing bounds. Our sum-product construction uses factors with strict triangle inequalities on distinct triples, parameter-dependent lengths and shrinking dyadic weights, so it additionally recovers parameters by intrinsic cliques and fixes a prescribed closed subset. Iliadis, Ivanov and Tuzhilin ([Theorem 4.1](https://doi.org/10.1016/j.topol.2017.02.050)) describe the sufficiently small neighborhoods of generic finite metric spaces in the fixed-cardinality subspace; Nakajima, Yamauchi and Zava ([Nakajima, Yamauchi and Zava](https://arxiv.org/abs/2502.11615v1)) establish its dimension and the dimension of the at-most-$n$ subspace. The present argument establishes the recognition properties of the whole finite subspace, without claiming a homeomorphism of pairs. Koshino ([Koshino](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1987-09.pdf)) treats the distinct hyperspace of finite subsets of a fixed ambient space.

Gouëzel ([Gouëzel](https://arxiv.org/abs/2108.13660v1)) previously formalized the ambient Gromov–Hausdorff space, including its metric and core properties, in Lean. The [Mathlib formalization](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/MetricSpace/GromovHausdorff.lean) uses the Hausdorff distances of isometric copies of compact spaces. For the finite subspace we instead construct the finite correspondence metric directly. This previous formalization is not a classification of the topology of the finite subspace.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/78b7e24ef93697fadc2a8682b8f82d8d65c9e4bf/results/analysis-and-dynamical-systems/bcz-finite-gromov-hausdorff-sigma/lean) verifies the correspondence metric quotient, compact exhaustion (including the finite-cube embeddings), local contractions, absolute retract transfer, marker construction and recovery, and both approximation properties. It proves the homeomorphism with two additional mathematical inputs: Haver's theorem and Mogilski's criterion, precisely as stated and applied above. The finite-dimensionality predicate uses the equivalent finite-cube characterization for compact metric spaces. The identification with the standard Gromov–Hausdorff space uses the classical correspondence formula (1); uniqueness of a metric model with this formula and finite array representatives is also verified.

## AI Usage

OpenAI Dot developed and formalized the distance interpolation, marker construction and topological recognition argument.

## AI Reviewers

Separate AI reviewers checked the original and revised proofs, the sources and the external inputs. The second reviewer also rebuilt the Lean modules.

## Revision history

Compared with the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/analysis-and-dynamical-systems/bcz-finite-gromov-hausdorff-sigma/note.pdf), the compact-stratum embedding, local contraction, absolute retract and strong $Z$ arguments have simpler or more explicit proofs. The marker construction uses direct dyadic weights; the conclusion and scope are unchanged.

## References

1. D. F. Addis and J. H. Gresham. A class of infinite-dimensional spaces. Part I: Dimension theory and Alexandroff's problem. *Fundamenta Mathematicae*, 101(3):195–205, 1978.  
   [doi:10.4064/fm-101-3-195-205](https://doi.org/10.4064/fm-101-3-195-205)
2. Taras Banakh, Robert Cauty, and Michael Zarichnyi. Open Problems in Infinite-Dimensional Topology. In Elliott Pearl, editor, *Open Problems in Topology II*, pages 601–624. Elsevier, 2007.  
   [doi:10.1016/B978-044452208-5/50056-9](https://doi.org/10.1016/B978-044452208-5/50056-9)
3. Sébastien Gouëzel. Formalizing the Gromov–Hausdorff space, 2021. CICM 2021, Workshop on Formal Mathematics for Mathematicians.  
   [arXiv:2108.13660v1](https://arxiv.org/abs/2108.13660v1)
4. William E. Haver. Locally contractible spaces that are absolute neighborhood retracts. *Proceedings of the American Mathematical Society*, 40(1):280–284, 1973.  
   [doi:10.1090/S0002-9939-1973-0331311-X](https://doi.org/10.1090/S0002-9939-1973-0331311-X)
5. Stavros Iliadis, Alexander O. Ivanov, and Alexey A. Tuzhilin. Local structure of Gromov–Hausdorff space, and isometric embeddings of finite metric spaces into this space. *Topology and its Applications*, 221:393–398, 2017.  
   [doi:10.1016/j.topol.2017.02.050](https://doi.org/10.1016/j.topol.2017.02.050) · [arXiv:1604.07615v1](https://arxiv.org/abs/1604.07615v1)
6. Yoshito Ishiki. The topology of Gromov–Hausdorff space, 2026.  
   [arXiv:2609.09639v6](https://arxiv.org/abs/2609.09639v6)
7. Katsuhisa Koshino. [Topological structures of hyperspaces of compact/finite sets](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1987-09.pdf). *RIMS Kôkyûroku*, 1987:55–66, 2016.
8. J. Mogilski. Characterizing the topology of infinite-dimensional $\sigma$-compact manifolds. *Proceedings of the American Mathematical Society*, 92:111–118, 1984.  
   [doi:10.1090/S0002-9939-1984-0749902-8](https://doi.org/10.1090/S0002-9939-1984-0749902-8)
9. James R. Munkres. *Topology*. Prentice Hall, 2nd edition, 2000.
10. Hiroki Nakajima, Takamitsu Yamauchi, and Nicolò Zava. Topological dimension of the Gromov–Hausdorff and Gromov–Prokhorov spaces. *Journal of the Mathematical Society of Japan*, 2025 preprint, accepted.  
   [arXiv:2502.11615v1](https://arxiv.org/abs/2502.11615v1)
11. Oryslava Shabat and Michael Zarichnyi. [Manifolds modeled on countable direct limits of absolute extensors](https://orbilu.uni.lu/bitstream/10993/14164/1/TM18-2008.pdf). *Travaux mathématiques*, 18:111–123, 2008.
