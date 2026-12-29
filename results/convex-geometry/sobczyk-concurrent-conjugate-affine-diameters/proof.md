# Convex bodies without concurrent conjugate affine diameters (1964)

Alexey Kravatskiy

Research led by OpenAI Dot.

## Conjecture and antecedents

For a compact convex body $K\subset\mathbb R^d$ with nonempty interior, an affine diameter joins points in opposite parallel supporting hyperplanes. A system of $d$ such diameters is conjugate if their directions are independent and the supporting hyperplanes for each diameter are parallel to the other $d-1$ directions. Sobczyk's [1964 conjecture, p. 445](https://web.archive.org/web/20180724204953id_/http://www.ams.org/journals/proc/1964-015-03/S0002-9939-1964-0161221-7/S0002-9939-1964-0161221-7.pdf#page=8) asks whether every bounded convex region is of standard type: some translate $D$ and basis $(v_1,\ldots,v_d)$ satisfy $P_jD=L_j\cap D$, where $L_j=\mathbb Rv_j$ and $P_j(\sum_i x_iv_i)=x_jv_j$.

For $d\ge2$ this is equivalent to having a conjugate system whose segments meet at one point. If the coordinate equalities hold, the endpoints of each interval realize the corresponding coordinate extremes and thus lie in opposite parallel supporting hyperplanes parallel to the other axes. Each interval contains the origin because a distinct nonempty axis section projects to zero. Conversely, translate the common point of a conjugate system to the origin and use the directions as a basis; the endpoints attain the coordinate extrema and convexity fills the interval. [Soltan (2005), p. 60](https://doi.org/10.1016/j.exmath.2005.01.019) also states this common-point formulation. The weaker nonconcurrent formulation is already known by symmetrization.

[Makeev (2003), pp. 253–254](https://www.mathnet.ru/eng/znsl1127), English translation [2005](https://doi.org/10.1007/s10958-005-0413-7), gives the dimension obstruction $k(d)(k(d)-1)\le2d$ for the number of concurrent *orthogonal* affine diameters guaranteed in every $d$-dimensional body. General conjugate diameters need not be orthogonal. We realize the obstruction within constant-width bodies, where the requirements are equivalent.

## Theorem

For every $d\ge4$, there are constant-width-two bodies arbitrarily close to the unit ball with no concurrent conjugate system of $d$ affine diameters. More precisely, for an open dense set of full Lebesgue measure of sufficiently small homogeneous cubic polynomials $P$, the body with support function $h_P(u)=1+P(u)$ for $\|u\|=1$ has no line-concurrent conjugate system.

## Proof

Let $V$ be the space of real homogeneous cubics, $N=\dim V=\binom{d+2}{3}$. Define

$$
H_P(x)=\|x\|+\frac{P(x)}{\|x\|^2}\quad(x\ne0),\qquad H_P(0)=0.
$$

On the unit sphere the Hessian of the norm restricts to the identity on the tangent space $u^\perp$. The perturbation Hessian depends continuously on $u$ and linearly on $P$. Thus on some small open coefficient ball $B$ we have $D^2H_P(u)|_{u^\perp}>0$ and $|P(u)|<1/2$ uniformly. Homogeneity gives $D^2H_P(x)x=0$ and transfers the Hessian inequality to each $x\ne0$. So $H_P$ is convex on lines not passing through the origin. On a line through the origin in unit direction $u$ the two slopes, $-H_P(-u)$ and $H_P(u)$, have difference $2$, since $P$ is odd. Hence $H_P$ is globally convex.

The set

$$
K_P=\{z:z\cdot x\le H_P(x)\text{ for every }x\in\mathbb R^d\}
$$

is a convex body, by the bounds $\|x\|/2\le H_P(x)\le3\|x\|/2$. Convexity and Euler's identity show that $\nabla H_P(u)$ lies in $K_P$ and attains $H_P(u)$ in direction $u$. Any maximizer is a subgradient at $u$, so differentiability makes this contact point unique. Thus $H_P$ is indeed the support function; $H_P(u)+H_P(-u)=2$ gives width $2$.

Put $m_P(u)=\nabla P(u)-2P(u)u$, an even function of the unit vector $u$. The two opposite contact points are

$$
x_\pm(u)=\pm u+m_P(u).
$$

Every affine diameter is one of these segments, with direction $u$. Its containing line is $\ell_P(u)=m_P(u)+\mathbb Ru$. Since the supporting hyperplanes are perpendicular to their own diameter, the normalized directions of every conjugate system are an orthonormal basis, and any such basis gives a conjugate system.

For an orthonormal basis $(u_1,\ldots,u_d)$, a point $p$ can lie on all the lines $\ell_P(u_i)$ only if

$$
p\cdot u_j=\nabla P(u_i)\cdot u_j\qquad(i\ne j).
$$

For each $j$, the $d-1$ entries on the right must therefore be equal. Conversely, set the coordinate $p\cdot u_j$ to their common value. Then $p-m_P(u_i)\in\mathbb Ru_i$ for every $i$, establishing concurrence.

For the standard basis $(e_1,\ldots,e_d)$, the off-diagonal evaluation map

$$
T:V\longrightarrow\mathbb R^{d(d-1)},\qquad T(P)_{ij}=\nabla P(e_i)\cdot e_j\quad(i\ne j)
$$

is surjective. Indeed $x_i^2x_j$ has gradient $e_j$ at $e_i$ and zero gradient at every other basis vector, so it realizes precisely the coordinate vector $(i,j)$. For each column $j$ equality of its off-diagonal entries imposes $d-2$ independent conditions. The columns are disjoint, hence the standard-frame concurrence subspace $W\subset V$ has codimension $d(d-2)$.

If $U\in O(d)$ has columns $u_i$, the chain rule identifies the concurrence equations of $P$ in that frame with those of $P\circ U$ in the standard frame. The bad set is therefore exactly the image of the smooth map

$$
O(d)\times W\longrightarrow V,\qquad (U,Q)\longmapsto Q\circ U^T .
$$

Its domain has dimension $d(d-1)/2+N-d(d-2)=N-d(d-3)/2<N$ for $d\ge4$. Cover it by countably many compact chart boxes on which the map is Lipschitz. Covering a box of dimension $M<N$ by $O(\delta^{-M})$ cubes of side $\delta$ covers its image by sets of diameter $O(\delta)$ and total $N$-volume $O(\delta^{N-M})\to0$. Thus the image has measure zero. It is also closed: if $P_n\to P$ and $P_n\circ U_n\in W$, compactness of $O(d)$ gives a subsequence $U_n\to U$, and $P\circ U\in W$ by closedness.

The complement in $B$ is open, dense and of full measure. For each of these polynomials $K_P$ has no line-concurrent conjugate system, hence no concurrent conjugate segments and is not of standard type. Uniform convergence of support functions as $P\to0$ gives Hausdorff convergence to the unit ball. □

## Related results

The positive three-dimensional case is known: [Makeev (1998/2001), Theorem 1](https://doi.org/10.1023/A:1011346317749) gives three concurrent orthogonal affine diameters. His later [Theorem 2(1), p. 254](https://www.mathnet.ru/eng/znsl1127) guarantees a circumscribed rectangular parallelepiped of a smooth three-dimensional body whose three opposite-facet affine diameters concur; they are conjugate. Compact convex approximation extends that conclusion by taking convergent orthonormal frames and contact points, with positive widths in the limit. His four-dimensional result guarantees one of four orthogonal affine diameters intersects the other three, not that they share a single point. [Makeev–Zvagel'skii (2013/2016)](https://doi.org/10.1007/s10958-016-2684-6) proves a weaker conclusion with separate shifts to a common midpoint.

Odd support-function perturbations are classical; [Bryant (2015)](https://mathoverflow.net/questions/222159/algebraic-surface-of-constant-width/222161#222161) describes the construction and cubic algebraic examples in dimension three. [Weber–Wojciechowski (2017)](https://arxiv.org/abs/1608.00495v1) count conjugate systems without concurrence. The contribution of the present proof is the finite cubic rank realization of the obstruction inside constant-width bodies, not the general dimension-counting idea.

**AI Usage:** OpenAI Dot developed the proof and drafted this note. **AI Reviewers:** A separate OpenAI Dot researcher independently verified the source, geometric equivalence, support-function and incidence proof, and related work; the review identified the earlier Makeev count and three-dimensional theorem credited here. No Lean formalization is claimed.

## AI Reviewers

The note was independently reviewed.
