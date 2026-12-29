# The polynomial inversion gap of free-group automorphisms

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For a free group of fixed finite rank, the word-length norm of the inverse of an automorphism is bounded polynomially by the norm of the automorphism. This answers a question of Ladra, Silva and Ventura. More precisely, the automorphism inversion gap has the same growth as the outer automorphism inversion gap multiplied by the input length, up to multiplicative constants and linear rescaling of the argument. The upper bound follows from an estimate on a single conjugator, and the reverse comparison from the geometry of axes in a Cayley tree.

## 1. The inversion gaps

Let $F_r$ be the free group on a fixed basis $a_1,\dots,a_r$, $r\geq2$. Write $|g|$ for reduced-word length. The norms of an automorphism $\phi$ and an outer automorphism $\Phi$ are
$$
\|\phi\|=\sum_{i=1}^r|\phi(a_i)|,\qquad \|\Phi\|=\min_{[\phi]=\Phi}\|\phi\|.
$$
Here $[\phi]$ denotes the coset of inner automorphisms. Following [1], define
$$
\alpha_r(n)=\max\{\|\phi^{-1}\|:\phi\in\operatorname{Aut}(F_r),\ \|\phi\|\leq n\},
$$
$$
\beta_r(n)=\max\{\|\Phi^{-1}\|:\Phi\in\operatorname{Out}(F_r),\ \|\Phi\|\leq n\}.
$$
Finiteness of the maxima follows from finiteness of the set of reduced words of bounded length, and the outer minimum is attained because word lengths are integers. When $0\leq n<r$, both maxima are zero by convention.

Ladra, Silva and Ventura established the polynomial upper bound for $\beta_r$ [1, Corollary 4.6] and asked whether $\alpha_r$ is polynomially bounded: the first clause of Question 4.8 in [arXiv:1212.6749v1 (2012), p. 13](https://arxiv.org/pdf/1212.6749v1#page=13), and the standalone Question 1.10 in the revised [arXiv:1212.6749v3 (2015), p. 7](https://arxiv.org/pdf/1212.6749v3#page=7). The same question appears on p. 7 of the [institutional author-format manuscript](https://upcommons.upc.edu/bitstreams/1f3546ef-f08f-458b-9fab-9b93e5e0e119/download#page=7), not journal pagination. Their Remark 4.8 discusses the difficulty of controlling conjugators. In 2021 Miranda Pascual [3, Section 3.1, p. 17] proposed that $\alpha_r$ could be bounded in terms of $\beta_r$ times a polynomial, but left this unresolved.

**Theorem.** For every $r\geq2$ and integer $n\geq0$,
$$
\beta_r(n)\leq\alpha_r(n)\leq (1+rn/(r-1))\beta_r(n).
$$
For $n\geq r$, we also have
$$
\alpha_r((4r+1)n)\geq\frac{n-1}{6r}\,\beta_r(n).
$$
In particular, for fixed $r$, $\alpha_r$ and the function $n\mapsto n\beta_r(n)$ have the same growth up to multiplication by constants and linear rescaling of the input. If $\beta_r(n)\leq K_r n^{M_r}$ for $n\geq1$, then $\alpha_r(n)\leq C_rn^{M_r+1}$. Together with the known outer polynomial bound, this answers Question 1.10 affirmatively. It does not determine the exact higher-rank exponent asked for in Question 1.9.

## 2. Upper bound

Use ordinary function composition and write $I_h(g)=hgh^{-1}$. For any automorphism $\theta$, word-length subadditivity implies $|\theta(g)|\leq\|\theta\|\,|g|$, so $\|\psi\circ\phi\|\leq\|\psi\|\|\phi\|$.

For an inner automorphism,
$$
2(r-1)|h|+r\leq\|I_h\|\leq2r|h|+r. \tag{1}
$$
If $h=1$, the inequalities hold with equality. Otherwise the last letter of the reduced word for $h$ agrees, up to inversion, with at most one basis generator. For all other $r-1$ generators, the word $ha_ih^{-1}$ is cancellation-free and has length $2|h|+1$. The remaining image has length at least one. The upper bound follows from the triangle inequality.

Fix $\phi$ of norm at most $n\geq r$. Choose a minimum representative $\psi$ of $[\phi]^{-1}$, with norm $L\leq\beta_r(n)$. Then $\psi\circ\phi=I_h$ for some $h$, so by (1)
$$
2(r-1)|h|+r\leq\|I_h\|\leq nL.
$$
Since $\phi^{-1}=I_{h^{-1}}\circ\psi$,
$$
\|\phi^{-1}\|\leq L+2r|h|
\leq L+\frac{r}{r-1}(nL-r)
\leq (1+rn/(r-1))\beta_r(n).
$$
Taking the maximum proves the upper bound. For the other direction, a class $\Phi$ of norm at most $n$ has a minimum representative $\phi$, and $\|\Phi^{-1}\|\leq\|\phi^{-1}\|\leq\alpha_r(n)$. Thus $\beta_r(n)\leq\alpha_r(n)$. Both gaps are zero below $r$.

The polynomial bound now follows from the known Corollary 4.6 of [1], based on the thick-part quasi-symmetry of Outer Space by Algom-Kfir and Bestvina [2, Theorem 24 in arXiv:0910.5408v3].

## 3. Reverse comparison

The proof of [1, Theorem 4.4(i)] already amplifies a special family of inverses by composing with inner conjugation by a large power of a generator; [3, Theorem 3.7] also uses conjugation for a particular family. We apply the idea to an arbitrary class attaining the maximum $\beta_r(n)$, using uniform control of axes.

### Axes and short words

Let $T$ be the unit-edge Cayley tree of $F_r$. Its vertices are group elements; the word metric is $d(x,y)=|x^{-1}y|$, and the left action of the group is free on vertices. A nontrivial element $g$ translates along its axis $A_g$, with translation length $\tau(g)$ equal to its cyclically reduced word length. For any vertex,
$$
d(x,gx)=\tau(g)+2d(x,A_g). \tag{2}
$$
Indeed, the geodesic from $x$ to $gx$ runs through the nearest point of $x$ on the axis and its translate.

Two standard tree facts appear in [4, 1.5 and 1.10]:

* If the axes of $g,h$ are disjoint, then $\tau(gh)=\tau(g)+\tau(h)+2d(A_g,A_h)$. To see this in the Cayley tree, take the shortest bridge between the axes and conjugate its starting point to the identity. The cyclically reduced word for $g$, bridge word, cyclically reduced word for the conjugate of $h$ at the far endpoint, and reverse bridge concatenate cyclically without cancellation, because the bridge leaves and enters the axes in directions distinct from their own.
* If $g,h$ do not commute, their axes are disjoint or their common segment has length less than $\tau(g)+\tau(h)$. Otherwise, orient the translations consistently on a common segment of that length, inverting an element if needed. The two compositions carry its initial vertex to the same final vertex, contrary to freeness of the action on vertices unless the signed elements commute. This implies that the original elements commute as well.

Fix $n\geq r$. Choose $\Phi$ with $\|\Phi\|\leq n$ and $\|\Phi^{-1}\|=\beta_r(n)=B$. Choose a minimum representative $\phi$ of $\Phi$, and put $\rho=\phi^{-1}$, $b_i=\rho(a_i)$. Let
$$
H=\max\bigl(\{\tau(b_i):1\leq i\leq r\}\cup\{\tau(b_i b_j):1\leq i<j\leq r\}\bigr).
$$
Every element in this maximum is nontrivial, and $H\geq1$. Any two axes $A_{b_i},A_{b_j}$ have distance at most $H/2$ by the disjoint-axes formula (or distance zero if they intersect). Their closed $\lceil H/2\rceil$-neighborhoods are convex subtrees and intersect pairwise.

A finite family of pairwise-intersecting convex subtrees of a tree shares a vertex. Fix a root and choose the farthest among its nearest vertices on the subtrees, say $x$, on the selected subtree. For any other subtree, choose a vertex common to it and the selected subtree. Both nearest vertices lie on the geodesic from the root to this common vertex; because $x$ is farther out, it lies between the other projection and the common vertex and hence belongs to the other subtree.

Apply this to the axis neighborhoods. By (2) and minimality of the outer norm,
$$
B\leq\|I_{x^{-1}}\circ\rho\|=\sum_i d(x,b_i x)
\leq r(H+2\lceil H/2\rceil)\leq3rH. \tag{3}
$$

### Amplification by a power

Choose $w$ equal to $a_i$ or $a_ia_j$ with $i<j$, such that $\tau(\rho(w))=H$. Let $k=\rho(w)$ and $u=w^n$. Put $\phi'=I_u\circ\phi$; then
$$
\|\phi'\|\leq\|\phi\|+2r|u|\leq(4r+1)n.
$$
The inverse is $\rho'=\rho\circ I_{u^{-1}}=I_{\rho(u)^{-1}}\circ\rho$. Write $y=\rho(u)=k^n$, $A=\|\rho\|$, $A'=\|\rho'\|$.

Some $b=b_j$ does not commute with $k$, because all the $b_i$ generate the centerless free group and $k$ is nontrivial. Indeed, commuting with all the $b_i$ would mean that $w$ commutes with every basis generator; a reduced word commuting with two different generators must be a power of both, hence trivial. We have
$$
d(1,b)\leq A,\qquad d(y,by)=|y^{-1}by|\leq A'.
$$
By (2), the endpoint distances to $A_b$ are at most $A/2$ and $A'/2$.

The geodesic $[1,y]$ contains the segment of $A_k$ between its endpoint projections, of length $nH$. A geodesic has at most the sum of its endpoint distances to a convex subtree lying outside that subtree. This still holds if the geodesic misses the subtree, since its endpoints then have the same projection. It follows that the $nH$ segment lies outside $A_b$ for a length of at most $(A+A')/2$. Its remaining part lies in the intersection of $A_k$ and $A_b$ and has length at most $H+\tau(b)\leq H+A$ by the second axis fact. Thus
$$
nH\leq(A+A')/2+H+A,
$$
$$
(n-1)H\leq2\max(A,A').
$$
Since both $\rho$ and $\rho'$ invert automorphisms of norm at most $(4r+1)n$, (3) gives
$$
\alpha_r((4r+1)n)\geq\max(A,A')\geq(n-1)H/2\geq\frac{n-1}{6r}\,\beta_r(n).
$$
This completes the proof. The comparison is up to linear argument rescaling, not a pointwise reverse estimate at precisely the same $n$.

## References

1. Manuel Ladra, Pedro V. Silva and Enric Ventura. "Bounding the gap between a free group (outer) automorphism and its inverse." *Collectanea Mathematica* 67(3) (2016), 329–346. [DOI:10.1007/s13348-015-0133-3](https://doi.org/10.1007/s13348-015-0133-3), [arXiv:1212.6749](https://arxiv.org/abs/1212.6749) (2012); revised version [Question 1.10](https://arxiv.org/pdf/1212.6749v3#page=7).
2. Yael Algom-Kfir and Mladen Bestvina. "Asymmetry of Outer Space." *Geometriae Dedicata* 156 (2012), 81–92. [DOI:10.1007/s10711-011-9591-2](https://doi.org/10.1007/s10711-011-9591-2), [arXiv:0910.5408v3, Theorem 24](https://arxiv.org/pdf/0910.5408v3#page=15).
3. Àlex Miranda Pascual. [*The Gap between an Automorphism and its Inverse*](https://upcommons.upc.edu/bitstreams/2d5810dc-f756-48f1-8eac-b0a0428b5f5c/download#page=20), Master's thesis, Universitat Politècnica de Catalunya (2021), advisor Enric Ventura Capell, Section 3.1, p. 17.
4. Marc Culler and John W. Morgan. "Group actions on R-trees." *Proceedings of the London Mathematical Society* (3) 55(3) (1987), 571–604. [DOI:10.1112/plms/s3-55.3.571](https://doi.org/10.1112/plms/s3-55.3.571), [formulas 1.5 and 1.10](https://marc-culler.info/static/home/papers/RTrees.pdf#page=7).

## AI Usage

OpenAI Dot developed the argument and prepared the exposition.

## AI Reviewers

A separate AI reviewer independently checked the mathematical argument, exact source question and relevant prior work; no mathematical defect was found in that review. This is not a claim of human peer review or formal verification.
