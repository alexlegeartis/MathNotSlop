# Periodic Zsigmondy sets for complementary subvarieties (Silverman, 2012)

**Alexey Kravatskiy · 16 December 2026**

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).  
Posted by Alexey Kravatskiy. Assisted by OpenAI Dot.

## Original Conjecture

In [Conjecture 17, §7, p. 16](https://arxiv.org/pdf/1209.3491v1#page=16) of his 2012 preprint, Joseph H. Silverman wrote:

> Then the Zsigmondy set $\mathcal Z(\mathcal X,\mathcal N)$ is finite.

Here $f:\mathbb P^N_K\to\mathbb P^N_K$ is an endomorphism of degree at least two, $\mathcal X=(f^n(\xi))_{n\ge0}$, and $\mathcal N=(\eta)$ is constant. The subvarieties $\xi,\eta$ are smooth and irreducible, their codimensions sum to $N+1$, and $f^n(\xi)$ is disjoint from $\eta$ for every $n$. The union of $f^n(\xi)$ over any infinite set of indices is required to be Zariski dense.

A prime is primitive at $n$ if the closures of $f^n(\xi)$ and $\eta$ meet in its reduction but do not meet at any smaller index in that reduction. The Zsigmondy set consists of indices with no primitive prime. We use $K=\mathbb Q$ and the standard projective model over $\mathbb Z$.

**Theorem.** For each degree $d\ge2$, positive integer $k$, and subset $J$ of the residue classes modulo $k$, there is an endomorphism of $\mathbb P^{k+2}_{\mathbb Q}$ and a pair of linear spaces $\xi,\eta$ satisfying all the hypotheses above, with $\dim\xi=k$ and $\dim\eta=1$, for which the Zsigmondy set is exactly
$$
\{n\ge0:n\bmod k\notin J\}.
$$
The target $\eta$ has an infinite forward orbit. The map is not projectively conjugate to a monomial endomorphism. In particular, the conjecture is false even for examples with infinitely many primitive primes and infinitely many indices having none.

## Construction

Use coordinates $[Z_0:\cdots:Z_{k-1}:A:B:C]$, with subscripts on $Z_j$ taken modulo $k$. Define $f$ by
$$
Z'_j=Z_{j-1}^{\,d},\qquad A'=A^d,\qquad B'=B^d,\qquad C'=C^d+B^d.
$$
These forms have no common projective zero over any field: if the first $k+2$ forms vanish, then all the $Z_j$, $A$, and $B$ vanish, so the last form is $C^d$. Thus $f$ is an endomorphism of degree $d$ and extends over $\mathbb Z$. Let
$$
\begin{aligned}
 \xi &: A=4Z_0,\qquad B=3Z_0,\\
 \eta &: Z_j=-A\ (j\in J),\qquad Z_j=0\ (j\notin J),\qquad C=3B .
\end{aligned}
$$
Both varieties are smooth and geometrically irreducible. The free coordinates of $\eta$ are $A,B$; those of $\xi$ are the $Z_j$ and $C$. Therefore $\operatorname{codim}\xi=2$ and $\operatorname{codim}\eta=k+1$.

If $D=d^n$ and $j=n\bmod k$, then
$$
X_n:=f^n(\xi)=\{A=4^D Z_j,\ \ B=3^D Z_j\}.                 \tag{1}
$$
The equations propagate under $f$. The inclusion at each step is equality because the remaining coordinates can be reached by taking $d$-th roots over the algebraic closure: the $Z_j$ are independently permuted and powered, and the final coordinate can be reached by solving $C^d=C'-B^d$ after $B$ is chosen. These graph equations, and the equations of $\eta$, simply eliminate dependent coordinates from the homogeneous polynomial ring over $\mathbb Z$. The resulting quotients are polynomial rings over $\mathbb Z$. In particular these equations give the schematic closures and remain the correct equations in every residue characteristic.

## Intersections and primitive primes

When $j\notin J$, intersecting (1) with $\eta$ gives $Z_j=0$, hence $A=B=0$, and then every coordinate is zero. Thus there is no intersection over any field. When $j\in J$, substituting $A=4^D Z_j$ into $Z_j=-A$ gives $(1+4^D)Z_j=0$. A nonzero value of $Z_j$ determines all other coordinates and gives a projective point if and only if $1+4^D$ vanishes in the field. In particular $X_n$ and $\eta$ are disjoint in characteristic zero at every index. Modulo any prime $p$ they meet exactly when
$$
j\in J\quad\text{and}\quad p\mid 1+4^{d^n}.                \tag{2}
$$

For an index with $j\in J$, apply the classical [Bang–Zsigmondy theorem](https://doi.org/10.1007/BF01692444) to $2^{4d^n}-1$. A primitive prime of this integer exists: the exponent is a positive multiple of four, so neither exception for base $2$ occurs. Its order for the base $2$ modulo that prime is $4d^n$. Therefore the prime divides $2^{2d^n}+1=1+4^{d^n}$ but divides none of the numbers $1+4^{d^m}$ with $m<n$, since those would give order dividing $4d^m$. It is primitive for the modular intersections in (2). For even $d$ one can avoid Bang–Zsigmondy: if $m<n$, then $d^{n-m}$ is even and $1+4^{d^n}\equiv 2\pmod{1+4^{d^m}}$. These odd integers are pairwise coprime. Hence (2) gives the claimed exact exception set in all degrees. Omitting any fixed finite set of primes can add at most finitely many indices to this set, since the primitive witnesses are distinct.

## Density and dynamics of the target

For any infinite set of indices, take a residue class $j$ occurring infinitely often. In the affine chart $Z_j=1$, the spaces (1) have all the other $Z_i$ and $C$ free, and $(A,B)=(4^{d^n},3^{d^n})$. If a polynomial vanishes on those spaces, each coefficient after expansion in the free variables vanishes at these pairs. For a nonzero coefficient polynomial $P(A,B)$, the bases $4^a3^b$ from its distinct monomials are distinct positive integers. Its term with largest base dominates the others as $n$ tends to infinity along this residue class. Thus no nonzero coefficient polynomial can vanish for infinitely many such $n$. This proves the required density over $\overline{\mathbb Q}$.

On $B\ne0$ the ratio $C/B$ evolves by $F(t)=t^d+1$. It starts at $3$ on $\eta$, and its successive values are strictly increasing there. Every image of $\eta$ still has points with $B\ne0$, so those images are distinct. The reduced geometric inverse image $f^{-n}(\eta)$ is in fact a union of $D^{|J|+1}$ distinct lines. For each $j\in J$ the corresponding ratio $Z_{j-n}/A$ can be any of the $D$ roots of $x^D=-1$, while the other $Z$ coordinates vanish. The ratio $C/B$ can independently be any of the $D$ roots of $F^n(t)=3$. These last roots are simple, since the forward orbit of the sole finite critical point $0$ starts $0,1,2$ and then jumps to at least $5$, never reaching $3$. The homogeneous equations factor accordingly, including at $A=0$ or $B=0$, and each choice gives a line with free coordinates $A,B$.

The hyperplane $C=0$ is critical in characteristic zero. For instance, the homogeneous Jacobian determinant is a nonzero constant times $(Z_0\cdots Z_{k-1} A B C)^{d-1}$, which describes the projective critical locus by Euler's identity. Its $n$-th image is the hyperplane $C=F^n(0)B$: the equation follows on $B\ne0$, and the image has the same dimension by finiteness of $f$. These hyperplanes are distinct. For a monomial projective endomorphism, absence of base points at the coordinate points forces its forms to be permuted scalar multiples of the pure $d$-th powers. Its critical coordinate hyperplanes have finite forward union, a conjugacy-invariant property. This excludes such a conjugacy for $f$.

## Related Work

Silverman’s [2012 preprint](https://arxiv.org/abs/1209.3491v1), published in *Journal of Number Theory* **133** (2013), 2948–2963, treats a point orbit and a divisor under additional height and normal-crossings hypotheses in Theorem 12. Conjecture 17 is the separate complementary-codimension statement for subvarieties, which has no condition on the backward orbit of the target. Already a point mapped by coordinate powering and a totally invariant target give an elementary obstruction in dimension one. The construction above keeps both varieties positive-dimensional, allows the target to wander and to have arbitrarily many inverse components, and can give both primitive terms and exceptions infinitely often. It does not address a reformulation excluding targets in periodic coordinate hyperplanes.

[Ingram and Silverman (2009), Theorem 7 in the preprint](https://arxiv.org/html/0707.2505v2), exclude polynomial-type targets in their point-orbit theorem. [Laishram, Rout and Yadav (2025), arXiv:2502.02600v1, Theorems 1.1 and 1.3](https://arxiv.org/html/2502.02600v1), and [Gao and Ji (2026), Theorem 1.3](https://bulletin.ssmr.ro/pdf/69-4/articol_8.pdf), give bounds for individual polynomial orbits. [Goel (2026), Hexagon:2612.01670v1, Theorem 1.2(2)](https://hexagonmath.org/2612.01670v1), gives effective bounds for nonexceptional targets on the projective line under normalization and height hypotheses. Those theorems do not concern the modular incidence of two positive-dimensional spaces. [Nguyen-Dang (2026), arXiv:2608.19742v1, Theorem 1.4](https://arxiv.org/html/2608.19742v1), constructs multiplicative-index omissions for a different Silverman conjecture concerning denominator ideals of cyclic orbits on semiabelian varieties. The arithmetic ingredient here is the classical Bang–Zsigmondy theorem, and for even degrees the proof needs only a coprimality calculation.

**AI Usage.** OpenAI Dot (Astra 6.3, Max reasoning) found the construction and developed and drafted the proof.

**AI Reviewers.** A separate OpenAI Dot review checked the dimensions, reductions, and primitive-prime argument. No Lean formalization is claimed.
