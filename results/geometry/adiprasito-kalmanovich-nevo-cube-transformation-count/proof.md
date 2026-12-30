# The normal-projective transformation count for cubes grows linearly (2019)

Alexey Kravatskiy  
Research led by OpenAI Dot

## Abstract

We show that some combinatorial $d$-cubes require at least $d-\lfloor(1+\sqrt{1+4d})/2\rfloor$ normal transformations to reach the standard cube, regardless of the number of projective transformations. The obstruction is projective: after pulling back all projective operations, each normal operation contributes at most one ray center to a common transversal of the opposite-pair lines of the polar crosspolytope. An incidence dimension argument makes such a transversal impossible for sufficiently general realizations when too few centers are used. Together with the upper bound of Adiprasito, Kalmanovich and Nevo (2019), this establishes linear growth of the worst-case transformation count and rules out their proposed dimension-independent bound.

## 1. The historical question

A normal transformation replaces a polytope by a combinatorially equivalent one, with corresponding facets having the same unit outer normals. Projective transformations are taken between bounded full-dimensional polytopes. Adiprasito, Kalmanovich and Nevo showed that all combinatorial $d$-cubes are related by these operations. In Section 6 of the original 2019 preprint, they suggested that a constant number might suffice, possibly even a projective, a normal, and a projective transformation in succession. They explicitly left this possibility open and stated:

> How many normal and projective transformations are needed to transform any combinatorial cube into the standard one?
>
> [Adiprasito–Kalmanovich–Nevo (2019), Problem 16, p. 11](https://arxiv.org/pdf/1912.09554v1#page=11)

The [FPSAC 2020 version](https://www.mat.univie.ac.at/~slc/wpapers/FPSAC2020/112-Kalmanovich.pdf#page=10), Problem 6.1 and the preceding paragraph, repeats this question. The journal article, published online in 2023 and in print in 2024, gives the same question on [pp. 271–272](https://ems.press/content/serial-article-files/42564#page=11). Its Definition 5 and footnote 1 specify the normal correspondence, strengthening the same-set-of-normals formulation of the original preprint. The lower bound below works under either convention.

Let $T(d)$ denote the worst-case minimum total number of operations to reach the standard cube, with all intermediate polytopes combinatorial $d$-cubes. The upper bound $T(d)\le4d+2$ is already supplied by the [proof of Theorem 1(b), p. 268](https://ems.press/content/serial-article-files/42564#page=8). The missing issue addressed here is whether the dimension dependence can be eliminated, not the exact optimal integer in each dimension.

## 2. A lower bound

Put

$$
r_d=\left\lfloor\frac{1+\sqrt{1+4d}}2\right\rfloor,
\qquad b_d=\max\{0,d-r_d\}.
$$

**Theorem.** For every $d\ge2$ there is a combinatorial $d$-cube for which fewer than $b_d$ normal transformations cannot suffice, even if arbitrarily many projective transformations are allowed. Consequently

$$
\max\{0,2b_d-1\}\le T(d)\le4d+2
$$

and, in particular, $T(d)=\Theta(d)$. For every $d\ge4$, the proposed three-operation sequence of types projective, normal, projective does not suffice in general.

**Proof.** We first transfer the problem to polar crosspolytopes, then show that each normal step introduces at most one point into a projective incidence obstruction.

### Polarity

Translate each intermediate cube independently so that a chosen interior point becomes the origin. Neither the number nor the types of its steps change: normal equivalence is translation invariant, and a projective step is conjugated by the two translations. Take the standard target centered at the origin.

By polarity, a facet $a^{\mathsf T}x\le b$, $b>0$, becomes the polar vertex $a/b$. Thus a normal transformation of the cube is a positive scaling of each corresponding polar vertex along its ray through the origin. The origin remains interior, so two distinct vertices never lie on the same positive ray. Even a normal step specified only by its set of directions therefore gives a bijection of vertices. Also, a projective transformation of cubes induces a projective transformation of the polars: in homogeneous facet coordinates it acts by the inverse transpose of the projective matrix, with a fixed sign change in the last coordinate. See [Lemma 8](https://ems.press/content/serial-article-files/42564#page=5) for this duality.

The polar of a combinatorial cube is a combinatorial crosspolytope with $2d$ vertices. It is enough to show that a suitable such crosspolytope cannot be transformed to the standard one by a sequence with few ray steps.

### Tracking ray centers

Work in $\mathbb P(V)$, where $V=\mathbb R^{d+1}$. In affine coordinates a ray step with center the origin maps $(x,1)$ to $(\lambda x,1)$, $\lambda>0$. Hence in homogeneous coordinates, also after conjugation by a projective transformation, the new point has a representative

$$
v'=av+bo,\qquad a\ne0,
$$

where $o$ represents the center of the ray step. The coefficients may depend on the moved point.

Let there be $k$ ray steps. At each stage pull the current configuration back by the inverse of the chronological product $G$ of the projective transformations performed so far. A projective step replaces $G$ by $PG$, leaving the pulled-back configuration unchanged. A ray step then moves every pulled-back point along a line through one common center, the inverse image under $G$ of its actual center. Let $O\subset V$ be the vector space spanned by homogeneous representatives of these $k$ centers, so $\dim O\le k$.

By induction, the final pulled-back representative $w(u)$ of each initially labeled vertex $u$ satisfies

$$
w(u)=\alpha_u u+z_u,\qquad \alpha_u\ne0,\quad z_u\in O.
$$

Indeed each ray step multiplies the coefficient of $u$ by another nonzero coefficient and adds a vector in $O$.

In the standard crosspolytope all opposite-pair lines concur at one point distinct from the $2d$ vertices. After pulling back the final configuration, these lines still concur at a projective point $[q]$. They induce a perfect matching of the original labels. For each matched pair $u,v$, choose scalars $s,t$ with

$$
q=s w(u)+t w(v)
 =s\alpha_u u+t\alpha_v v+z,\qquad z\in O.
$$

Both $s$ and $t$ are nonzero, since $[q]$ is not an endpoint. Also, the original projective points $[u],[v]$ are distinct. Hence

$$
0\ne s\alpha_u u+t\alpha_v v
 \in\operatorname{span}(u,v)\cap\operatorname{span}(O,q).
$$

Thus all $d$ original matched-pair lines meet a common projective subspace of dimension at most $k$. This argument includes the case $q\in O$, and does not require the matching to have been preserved at each earlier step.

### An incidence obstruction

For $0\le k\le d-2$, consider the Grassmann manifold $G_1=\operatorname{Gr}(2,V)$ of projective lines in $\mathbb P^d$. It has dimension $2(d-1)$. Parameterize all ordered $d$-tuples of lines that meet some common projective $k$-flat as follows:

1. Choose a vector $(k+1)$-plane $W\subset V$, contributing $(k+1)(d-k)$ parameters.
2. Choose $d$ projective points $[x_i]\in\mathbb P(W)$, contributing $dk$ parameters.
3. Through each $[x_i]$ choose a projective line $L_i$, contributing $d(d-1)$ parameters.

These choices form a compact smooth iterated bundle, since the lines through a fixed projective point form $\mathbb P^{d-1}$. Its smooth forgetful map to $G_1^d$ has as its image precisely the line tuples admitting a common $k$-flat. This image is closed by compactness, including the case of lines contained in the flat.

The difference between the target and parameter-space dimensions is

$$
\begin{aligned}
&2d(d-1)-\big[(k+1)(d-k)+d(k+d-1)\big]\\
&\qquad=(d-k)(d-k-1)-d.
\end{aligned}
$$

If this number is positive, Sard's theorem implies that the image has measure zero and therefore empty interior. Accordingly the set of line tuples without a common $k$-flat is open and dense in $G_1^d$.

### Realizing general lines by crosspolytopes

Take an open neighborhood $\mathcal U$ of the labeled vertices $\pm e_1,\ldots,\pm e_d$ in the space of $2d$-point configurations in $\mathbb R^d$, sufficiently small that each hull remains a combinatorial crosspolytope containing the origin in its interior. To see that such a neighborhood exists, every original facet is a simplex on $d$ vertices, and all other vertices lie strictly on its interior side. These strict inequalities persist under sufficiently small perturbations, so all original facets persist. Their ridges already have two incident facets. Since the facet adjacency graph of a convex polytope is connected, there can be no additional facets. The interior condition also persists under small perturbation.

Fix any perfect matching of the $2d$ labels. The map from $\mathcal U$ to $G_1^d$ assigning the $d$ matched-pair lines is continuous and locally open. In fact, for lines sufficiently close to the given ones, one may choose the two endpoints on each nearby affine line by taking the nearest Euclidean points to the original endpoints. These endpoints remain distinct and converge to the original ones as the line tends to its original position. The pairs are disjoint, so the endpoint choices may be made independently for all $d$ lines.

Consequently, when $(d-k)(d-k-1)>d$, the configurations in $\mathcal U$ whose matched-pair lines admit no common $k$-flat form an open dense set. Intersect these open dense sets over the finitely many perfect matchings. The resulting set is open and dense, in particular nonempty. Every configuration in it violates the incidence condition proved above, no matter which final opposite-pair matching is induced. Its polar cube therefore cannot be transformed to the standard cube using $k$ or fewer normal steps, since a smaller-dimensional transversal can be extended to a $k$-flat.

### Counting operations

The integer $r_d$ is the largest integer $r$ with $r(r-1)\le d$. Whenever $k<d-r_d$,

$$
(d-k)(d-k-1)>d.
$$

If $b_d>0$, take $k=b_d-1$. This lies between $0$ and $d-2$, giving a cube that requires at least $b_d$ normal operations. If $b_d=0$ the lower bound is automatic.

A shortest admissible sequence can contain no two consecutive operations of the same type: normal equivalence is transitive, and successive projective maps compose into a projective map between the same endpoints. Thus $m$ normal operations in a shortest sequence require at least $m-1$ projective operations, giving

$$
T(d)\ge\max\{0,2b_d-1\}.
$$

The bound $T(d)\le4d+2$ from the proof of Theorem 1(b) of Adiprasito–Kalmanovich–Nevo now yields linear growth, since $r_d=\sqrt d+O(1)$. An initial translation, if needed, can be absorbed into the first projective operation of that construction. Finally $b_d\ge2$ for $d\ge4$, since $(d-1)(d-2)>d$. This rules out the suggested three-step pattern. $\square$

The proof gives the more explicit lower estimate $T(d)\ge 2d-2\sqrt d-O(1)$. In dimension one, any interval is affinely equivalent to the standard interval; the theorem makes no positive lower-bound assertion for that case or for $d=2$. Neither an exact value of $T(d)$ in each dimension nor the optimal leading constant is claimed.

## 3. Related results and scope

The normal-projective connectivity theorem, the polarity of normal and radial operations, and the linear upper bound are from Adiprasito, Kalmanovich and Nevo; see Definition 5, Lemma 8, Proposition 9 and the proof of Theorem 1(b). The preprint's concluding naive dimension comparison is also theirs. Our additional observation is that each ray step contributes at most one center to the common projective transversal of the opposite-pair lines, after pulling back the projective transformations. This leads to an incidence dimension obstruction, rather than a count of the parameter dimension of the transformations themselves.

Castillo, Doolittle, Goeckner, Ross and Ying study the type cones and Minkowski summands of cubes and use the known contractibility theorem. Maat uses the realization-space result in the study of hypercube-realizable sets and lopsidedness. These are distinct from the worst-case transformation-count lower bound. McMullen's bibliography places the reference to Adiprasito–Kalmanovich–Nevo in Section 14G, concerning lower-bound equality for face numbers. The present note resolves the explicit constant-number question immediately preceding Problem 16; it determines the order of growth in the numbered problem without claiming its exact optimum.

## AI Usage

OpenAI Dot developed the projective ray-center obstruction and the incidence proof in this note.

## AI Reviewers

An independent AI review checked the exact original question and the journal formulation, the projective and incidence arguments, the stated lower and upper bounds, and relevant literature.

## References

1. Karim Adiprasito, Daniel Kalmanovich and Eran Nevo. *On the realization space of the cube.* Journal of the European Mathematical Society 26(1), 261–273 (2024); published online 15 June 2023. [DOI:10.4171/JEMS/1361](https://doi.org/10.4171/JEMS/1361); original [arXiv:1912.09554v1](https://arxiv.org/abs/1912.09554v1), 19 December 2019.
2. Karim Adiprasito, Daniel Kalmanovich and Eran Nevo. *[On the realization space of the cube](https://www.mat.univie.ac.at/~slc/wpapers/FPSAC2020/112-Kalmanovich.pdf).* Séminaire Lotharingien de Combinatoire 84B (2020), Article 80, 12 pp.
3. Federico Castillo, Joseph Doolittle, Bennet Goeckner, Michael S. Ross and Li Ying. *Minkowski summands of cubes.* Bulletin of the London Mathematical Society 54(3), 996–1009 (2022). [DOI:10.1112/blms.12610](https://doi.org/10.1112/blms.12610); [arXiv:2009.07252v1](https://arxiv.org/abs/2009.07252v1).
4. Matthew T. Maat. *Strategy Improvement, the Simplex Algorithm and Lopsidedness.* [arXiv:2509.16075v1](https://arxiv.org/abs/2509.16075v1) (2025).
5. Peter McMullen. *Convex Polytopes and Polyhedra.* Cambridge University Press (2026), published online 22 December 2025. [DOI:10.1017/9781009699976](https://doi.org/10.1017/9781009699976); [References, entry [8]](https://doi.org/10.1017/9781009699976.025).
