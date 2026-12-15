# Well-Balanced Tiling Cohomology Without a Weakly Pattern-Equivariant Primitive

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

We disprove Conjecture 1.4 of Kelly and Sadun in every dimension $d\ge2$. A three-label tiling of the unit grid carries a top-dimensional cochain that is the coboundary of a bounded cochain, but not of any weakly pattern-equivariant one. The labels record a horizontal difference of a hidden binary array. On arbitrarily large cubes the discrepancy is proportional to the boundary area, although the tiling agrees in growing neighborhoods of opposite faces. This also gives smooth positive densities admitting bounded transport but no bounded weakly pattern-equivariant transport.

## 1. The conjecture

Let $T$ be a repetitive aperiodic tiling of $\mathbb R^d$ of finite local complexity, with translation hull $\Omega_T$. We use the cellular definitions of Kelly and Sadun [1, Section 2]. A real cochain is *strongly pattern-equivariant* (strongly PE) if its value on each oriented cell is determined by the patch in some fixed radius about the cell, up to translation. A *weakly PE* cochain is a uniform limit of strongly PE cochains. Strongly PE cochains compute $\check H^*(\Omega_T;\mathbb R)$.

A strongly PE $d$-cochain $\alpha$ is *well balanced* if for all finite patches $P$,

$$
|\langle\alpha,P\rangle|\le c_1+c_2|\partial P|
$$

with fixed constants, where $|\partial P|$ is the boundary area. Its class is *asymptotically negligible* if $\alpha=\delta\beta$ for a weakly PE $(d-1)$-cochain $\beta$. This condition is unchanged on adding a strongly PE coboundary. Kelly and Sadun conjectured that every well-balanced class is asymptotically negligible [1, Conjecture 1.4]. They proved this in dimension one and for certain cut-and-project tilings [1, Theorem 1.5].

**Theorem 1.** For every $d\ge2$, there is a repetitive aperiodic tiling $T$ by unit cubes with three labels and a strongly PE $d$-cochain $\alpha$ such that

$$
|\langle\alpha,P\rangle|\le |\partial P|
 \quad\text{for every finite patch }P,
$$

but $[\alpha]\in\check H^d(\Omega_T;\mathbb R)$ is not asymptotically negligible.

## 2. Two blocks with the same internal differences

Write lattice coordinates as $(x,y)\in\mathbb Z\times\mathbb Z^{d-1}$. We build binary blocks $A_k,B_k$ of side $L_k$, indexed from zero in each coordinate. Start with $L_1=1$, $A_1=0$, $B_1=1$, and put

$$
q_k=d\,2^{k+4},\qquad L_{k+1}=q_k L_k.
$$

Each new block is a $q_k\times\cdots\times q_k$ array of old blocks. For each fixed transverse index $t\in\{0,\ldots,q_k-1\}^{d-1}$ specify its horizontal row as follows.

If any coordinate of $t$ is $0$ or $1$, use the same row in both new blocks:

$$
A_k,\ B_k,\ A_k,\ A_k,\ \ldots,\ A_k .
$$

Otherwise fill the row entirely with $A_k$ in $A_{k+1}$ and entirely with $B_k$ in $B_{k+1}$. In particular, the first two positions in every direction give a subarray of $2^d$ blocks: the left half consists of copies of $A_k$, the right half of copies of $B_k$. In the plane this is the array

$$
\begin{pmatrix} A_k & B_k\\ A_k & B_k\end{pmatrix}.
$$

Define sets of transverse coordinates in a single direction by

$$
G_1=\{0\},\qquad
 G_{k+1}=\bigcup_{a=2}^{q_k-1}(aL_k+G_k).
$$

Call a row of a level-$k$ block good if its transverse position is in $G_k^{\,d-1}$.

**Lemma 2.** More than three quarters of the rows are good. On each good row $A_k$ is identically zero and $B_k$ identically one. The remaining rows agree in the two blocks and begin and end with zero. In particular, all horizontal first differences taken inside $A_k$ and $B_k$ agree.

*Proof.* The fraction of good rows is

$$
\prod_{\ell=1}^{k-1}(1-2/q_\ell)^{d-1}
 \ge 1-(d-1)\sum_{\ell=1}^{\infty}2/q_\ell
 =1-\frac{d-1}{8d}.
$$

The assertions about entries hold at level one. In a row of repeated copies they follow from the corresponding assertion at the previous level. In a common row of blocks the entries coincide, and both end blocks are $A_k$, whose outermost entries are always zero by induction. ∎

Nest the $A_k$ blocks by placing $A_k$ in $A_{k+1}$ at block index $q_k/2$ in every direction, starting with $A_1$ at the origin. The distances to all outer faces tend to infinity. This defines an array $b$ on $\mathbb Z^d$ tiled at each level by the two prescribed blocks. The actual tiling $T$ records only

$$
\alpha(x,y)=b(x+1,y)-b(x,y)\in\{-1,0,1\}
$$

on the unit cube with lower corner $(x,y)$. In particular, $b$ is not an extra label.

**Lemma 3.** The tiling $T$ has finite local complexity, is repetitive, and has no nonzero period. Every tiling in its translation hull has the same properties.

*Proof.* The first assertion holds by the finite labeling of the grid. Each finite patch, including the extra column needed to take differences, fits inside some nested $A_k$. Every level-$(k+1)$ block contains a copy of that $A_k$, so occurrences have bounded gaps. This proves repetitivity and hence minimality of the hull.

Every period is an integer vector $(h,v)$ because it preserves the grid. In the $2^d$-block subarray described above use local coordinates in $[0,2L_k)^d$, and write $L=L_k$. On the first transverse copy, Lemma 2 gives

$$
\alpha(L-1,y)=\mathbf 1_{G_k^{\,d-1}}(y)
 \qquad (y\in\{0,\ldots,L-1\}^{d-1}).
$$

If $h\ne0$, choose $k$ so large that $|h|<L$ and some $y,y+v$ both belong to $G_k^{\,d-1}$. Such a pair exists because more than three quarters of the rows are good and translation by the fixed vector $v$ leaves only $O_v(L^{d-2})$ rows outside the box. The shifted difference at $(L-1+h,y+v)$ is internal to a constant row and hence zero, contradicting periodicity.

If $h=0$ but $v\ne0$, choose a coordinate $i$ with $|v_i|=\|v\|_\infty$, reversing the period to make $v_i>0$. Take $k\ge2$ with $l=L_{k-1}>v_i$. Set $y_i=3l-1$ and $y_j=L/2-1$ for $j\ne i$. All coordinates belong to $G_k$ because $l-1\in G_{k-1}$. Subtract $v$ repeatedly until coordinate $i$ first drops below $2l$. The total decrease in this coordinate is at most $l+v_i-1<2l$, so it stays nonnegative. All other coordinates change by less than $2l$ and remain in the box. The new row is not good, contradicting the displayed identity. Thus $T$ has no period. A fixed period in any element of the hull would hold throughout the hull by closedness, translation invariance and minimality. ∎

## 3. Opposite faces and the discrepancy

**Lemma 4.** For arbitrarily large $L=L_k$ there is a grid cube $Q$ of side $L$ with

$$
\langle\alpha,Q\rangle>\tfrac34 L^{d-1}.
$$

For each pair of opposite faces the translation identifying them matches their entire radius-$L/8$ patches, including the neighborhoods of their edges and corners.

*Proof.* In the same subarray take $Q=[L/2,3L/2]^d$. Summing the horizontal difference along each row of $Q$ gives

$$
b(3L/2,y)-b(L/2,y)
 =\mathbf 1_{G_k^{\,d-1}}(y\bmod L).
$$

Here the transverse coordinates run once through all residue vectors modulo $L$. Lemma 2 proves the bound.

Consider all tiles meeting the closed $L/8$ neighborhood of a face. Their lower corners, and the points one step to the right used to compute $\alpha$, lie within $L/8+2$ in each coordinate of some point on that face. For $L$ large, this is less than $L/2$. Thus for the two faces perpendicular to the first axis, the differences on the left are internal to copies of $A_k$, and the corresponding differences on the right are internal to copies of $B_k$ at the same offsets. They agree by Lemma 2, also across transverse seams. For a pair perpendicular to any transverse axis, translation by $L$ in that axis preserves the binary entries themselves in the indicated neighborhoods: the two transverse copies are identical. This comparison includes the horizontal seam between the two block types. The margin to the exterior of the subarray is at least $L/2$ for every point on every face, so none of these comparisons requires omitting any corner. ∎

*Proof of Theorem 1.* Regard $\alpha$ as a cochain on the positively oriented unit cubes. Orient each facet using its positive coordinate normal, with the outward-normal-first convention. Assign $b(x,y)$ to the unit facet normal to the first axis at coordinate $x$ with transverse lower corner $y$, and zero to the other facets. This bounded cochain has coboundary $\alpha$, so summing over any patch cancels all internal facets and proves the well-balanced estimate.

Suppose now that $\delta\beta=\alpha$ for a weakly PE cochain $\beta$. Choose a strongly PE cochain $\gamma$ with $\|\beta-\gamma\|_\infty<1/(4d)$. For a cube from Lemma 4 with $L/8$ larger than the determining radius of $\gamma$, every pair of opposite faces has equal $\gamma$ sums in corresponding orientations. Their boundary orientations are opposite, so $\langle\gamma,\partial Q\rangle=0$. Consequently

$$
|\langle\alpha,Q\rangle|
 =|\langle\beta-\gamma,\partial Q\rangle|
 <\frac{2d L^{d-1}}{4d}=\tfrac12 L^{d-1},
$$

contradicting Lemma 4. ∎

## 4. Mass transport

**Corollary 5.** There exist smooth, strictly positive, strongly PE mass densities on $T$ for which a bounded transport exists but no bounded weakly PE transport exists.

*Proof.* Choose a nonnegative smooth bump $\psi$ supported inside $(0,1)^d$ with integral one. For $M>1+\|\psi\|_\infty$ take

$$
f_1(u)=M+\sum_{z\in\mathbb Z^d}\alpha(z)\psi(u-z),
 \qquad f_2(u)=M .
$$

The unit cells $C_z=z+[0,1)^d$ have respective masses $M+\alpha(z)$ and $M$. From $C_z$ send mass $b(z+e_1)$ to $C_{z+e_1}$ and keep $M-b(z)$ in $C_z$, where $e_1$ is the first coordinate vector. For each transfer use the product of the normalized source density and the uniform probability density on the receiving cell, scaled by the indicated mass. The outgoing mass is $M-b(z)+b(z+e_1)=M+\alpha(z)$, and the incoming mass is $M-b(z)+b(z)=M$. Thus the marginals are as prescribed, and the distance traveled is at most $\sqrt{d+3}$.

For completeness, suppose there were a bounded weakly PE transport. For each displacement $t\in\mathbb Z^d$ the mass sent from $C_z$ to $C_{z+t}$ is a weakly PE function of $z$ by the integral definition in [1, Section 2]. Indeed, use the two fixed closed cubes $[0,1]^d$ and $t+[0,1]^d$ translated together by $z$; boundaries carry no mass because the marginals have densities. Only finitely many $t$ occur, since the transport distance is bounded. Route each such transfer along the grid path taking its coordinate steps in order. The signed amount crossing each oriented facet is a finite sum of translates of these functions, hence a weakly PE cochain. Its coboundary is the outward mass minus the inward mass, namely $\alpha$. This contradicts Theorem 1. ∎

## AI Usage

OpenAI Dot developed the construction and proof and drafted this note.

## References

1. M. Kelly and L. Sadun. [Pattern equivariant mass transport in aperiodic tilings and cohomology](https://doi.org/10.1093/imrn/rnz310). International Mathematics Research Notices 2021, no. 19, 15121–15142. [Preprint, Conjecture 1.4](https://arxiv.org/pdf/1809.09789#page=4).
