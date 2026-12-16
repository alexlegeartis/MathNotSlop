# Integral points for two distinct rational maps (Corvaja–Sookdeo–Tucker–Zannier, 2012)

**Alexey Kravatskiy · 16 December 2026**

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).  
Posted by Alexey Kravatskiy. Assisted by OpenAI Dot.

## Original Question

[Corvaja, Sookdeo, Tucker and Zannier, §7, arXiv:1201.1313v1 (2012)](https://arxiv.org/html/1201.1313v1#S7):

> Hence, we may expect that an analog of Theorem 3.1 holds in this case.

**What the question asks.** Given two rational maps of the same degree $d > 1$ whose second iterates have no common critical value, must the points integral relative to the second inverse image of the diagonal lie in a proper closed subset? Theorem 3.1 in the source gives non-density in the one-map setting. Our Theorem 1 makes the two-map non-density statement effective. The finite-list conclusion in Theorem 2 is an additional result.

## Setting and results

[Corvaja, Sookdeo, Tucker and Zannier, §7](https://arxiv.org/html/1201.1313v1#S7) (5 January 2012; *J. reine angew. Math.* 706 (2015), 19–33) asked for the analogue of their Theorem 3.1 for two rational maps with disjoint sets of critical values for their second iterates. The analogue is non-density, and they already gave the implication from Vojta’s conjecture. The arXiv text prints bidegree $(2d,2d)$; the second iterates have degree $d^2$, so the bidegree is $(d^2,d^2)$. We make their implication effective using [OpenAI, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), and give a second reduction using a smooth projective cyclic cover. The additional result in §3 computes the finite list of sufficiently deep pairs off the axes with a coordinate exceptional for the opposite map. The disjointness of the two critical-value sets is a hypothesis throughout. The finite-list statement has to allow exceptional coordinates, as the example in §4 shows.

Let $K$ be a number field, $S$ a finite set of places containing the archimedean places, and $f,g\in K(z)$ of degrees $d_f,d_g\ge2$. Write $\Phi=(f,g)$ on $X=\mathbb P^1\times\mathbb P^1$, let $\Delta$ be the diagonal, and put $D_j=(\Phi^j)^*\Delta$. We assume throughout
$
B(f^2)\cap B(g^2)=\varnothing ,
$
where $B(h)$ denotes the set of geometric critical values of $h$. The original question has $d_f=d_g$. The direct proof and the stronger result allow unequal degrees. We call a $K$-point $S$-integral relative to a divisor if its reduction avoids the closure of its support in the indicated model at every finite place outside $S$. Relative to $\Delta$ in the product of the standard models, this says exactly that the two coordinates have different reductions there.

**Theorem 1 (the §7 question).** The $S$-integral points of $X(K)$ relative to $D_2$ lie in a computable proper closed $K$-subset of $X$.

**Theorem 2 (deep pairs and wandering orbits).** Let $E_h\subset\mathbb P^1(\overline K)$ be the exceptional set of $h$, i.e. points with finite full backward orbit. One can compute $N\ge2$, depending only on $K,S,f,g$, such that
$
 \{P=(x,y)\in X(K):\ \Phi^N(P)\text{ is $S$-integral relative to }\Delta,\ 
        f^N(x)\notin E_g,\ g^N(y)\notin E_f\}
$
is finite and can be computed. There is consequently a computable $M=M(K,S,f,g)$ such that for **every** pair of wandering starts $u,w\in\mathbb P^1(K)$ an $S$-integral pair $(f^m(u),g^n(w))$ has $\min(m,n)<M$. For specified $u,w$, all pairs with $f^m(u)\notin E_g$ and $g^n(w)\notin E_f$ are effectively listable, and all possible exceptional rows and columns can be identified. Finiteness on a row or column with an exceptional target is not asserted.

## 1. Geometry and direct proof of Theorem 1

The divisor $D_2$ is the fiber product of $f^2$ and $g^2$. Locally it is the zero set of the difference of their expressions in a common target parameter. On that zero set, at least one of the two differentials is nonzero by disjointness of critical values. Therefore $D_2$ is smooth, including over infinity. Its bidegree is $(d_f^2,d_g^2)$. Its projections have finite fibers, so every geometric component dominates both lines. Two such components have positive intersection on $X$, whereas different components of a smooth curve are disjoint. Thus $D_2$ is geometrically integral. The line bundle $K_X+D_2$ has bidegree $(d_f^2-2,d_g^2-2)$.

Theorem A of OpenAI computes $Z\subsetneq X$ and $C$ with $h_{K_X+D_2}\le d(K)+N_S^{(1)}(D_2,\cdot)+\varepsilon h_A+C$ at $K$-points off $Z$. With $A=\mathcal O(1,1)$, choose the heights given by the standard generating monomials and take $\varepsilon=1$. Then the log-canonical height is at least $2(h(x)+h(y))$. At $S$-integral points the truncated count vanishes; $d(K)$ is a fixed base-field term. Thus the remaining points have a computable height bound and can be enumerated by effective Northcott. Their union with $Z$ is the requested computable proper closed set. To enumerate bounded-height $K$-points in a projective embedding, one can enumerate the bounded-degree minimal polynomials of bounded-height coordinate ratios. Their coefficients are bounded by the elementary symmetric-polynomial bounds for the Mahler measure. This requires no Mordell–Weil computation.

## 2. A projective proof of Theorem 1 when the degrees are equal

Put $d=d_f=d_g$, $\ell=d^2$, and $L=\mathcal O_X(1,1)$. Let $s$ be the section of $L^\ell$ cutting out $D_2$. The cyclic cover $\pi:Y\to X$ in the total space of $L$, with equation $w^\ell=s$, is finite and projective. It is geometrically integral by the valuation-one Eisenstein test at the generic point of $D_2$. It is smooth away from $D_2$ by étaleness and smooth over $D_2$ by the local equation $w^\ell=t$ for a regular parameter $t$. If $R$ is the reduced inverse image of $D_2$, then $\pi^*D_2=\ell R$ and $\mathcal O_Y(R)=\pi^*L$, since $w$ cuts out $R$. The ramification formula gives
$
 K_Y=\pi^*\bigl(K_X+(\ell-1)L\bigr)=\pi^*L^{\ell-3},
$
which is ample, including $d=2$.

Enlarge $S$ to $S_1$ to include the finite primes needed for the equations, and all the prime divisors of one ideal representing each ideal class of $K$. Then $\mathcal O_{K,S_1}$ is a PID. Every point of $X(K)$ has homogeneous coordinate pairs primitive over that ring. Evaluating the bihomogeneous equation $s$ on a pair of primitive coordinate pairs gives an $S_1$-unit whenever the point was $S$-integral relative to $D_2$. Indeed a nonunit vanishes at one of the places outside $S_1$. Adjoining an $\ell$-th root of each generator of the finitely generated $S_1$-unit group (including a torsion generator) gives a single computable number field $K'$ over which all these points lift to $Y(K')$.

Apply Theorem A on $Y/K'$ with empty boundary and the big line bundle $\pi^*L$, whose chosen height is exactly the height of the image under $\pi$. Since $K_Y=(\ell-3)\pi^*L$, taking $\varepsilon=1/2$ gives a height bound away from a proper closed subset of $Y$. Because $\pi$ is finite, the image of that proper closed subset is proper in $X$. The other base points can be enumerated by bounded height. A finite union of Galois conjugates descends the resulting proper closed set to $K$. Qualitatively, projective Bombieri–Lang for this cover already suffices, without a conjecture for open pairs.

## 3. Deep inverse images of the exceptional curves

For a rational map $h$ of degree $d\ge2$, let $e_z(h)$ be its local degree at a geometric point. Riemann–Hurwitz gives at most two points with local degree $d$. The exceptional set $E_h$ consists of their fixed points and their cycles of length two that are totally ramified throughout. In fact a finite full backward orbit is closed under preimages; all its points have a preimage in it. These disjoint fibers exhaust the set by counting, so the map permutes the set and all its points have local degree $d$. Conversely a cycle of totally ramified points has no other preimages. This description is effective by solving the fixed point equations of $h^2$ and testing local degrees. It also shows that $E_h$ is completely invariant. If $h^k(z)=b\notin E_h$, no sequence of three consecutive local degrees along this segment can all equal $d$. There would be a repeated totally ramified point and hence a totally ramified cycle, forcing $b\in E_h$. Consequently
$
 \frac{e_z(h^k)}{d^k}\le
 \left(\frac{d-1}{d}\right)^{\lfloor k/3\rfloor}.                 \tag{1}
$

Take a computable $S_0\supseteq S$ outside which both maps extend to morphisms of the standard models, by including the primes in the denominators and homogeneous resultants of their defining forms. Use Theorem 1 with $S_0$ to find $Z$. At a place outside $S_0$, reduction commutes with iterates, and the support condition for $D_j$ is the equality of the two reduced images by $f^j$ and $g^j$. Thus if $\Phi^{k+2}(P)$ is $S$-integral relative to $\Delta$, then $Q=\Phi^k(P)$ is $S_0$-integral relative to $D_2$ and lies in $Z$. This uses only one intermediate time. For distinct maps, the $D_j$ need not be nested.

Consider a geometric curve component $C$ of $Z$ other than $D_2$. It meets $D_2$, which is ample. Choose a point $p$ of its smooth normalization over this intersection. If both projections of $C$ are nonconstant, at least one projection, denoted $a$, sends $p$ to a nonexceptional point for the corresponding map $h=f$ or $g$. Otherwise $f^2$ and $g^2$ would both ramify at the two coordinates of $p$ and have a common critical value. If $C=\{c\}\times\mathbb P^1$, the moving projection of a puncture belongs to $g^{-2}(f^2(c))$. These points are all nonexceptional for $g$ unless $f^2(c)\in E_g$, by complete invariance. In the latter case every $Q\in C$ gives $\Phi^2(Q)$ with first coordinate in $E_g$, which is excluded in Theorem 2. For a horizontal axis, interchange the roles. These are all the cases because an irreducible curve with a constant projection is an axis. No admissible $Q$ lies on $D_2$ itself.

For each remaining $C$, fix a choice of $p$ and $a$ as above. Let $B$ be any geometric component of $\Phi^{-k}(C)$. The map is finite, so $B$ maps onto $C$ and induces a finite map $\rho:\widetilde B\to\widetilde C$ of the smooth normalizations. With the matching coordinate map $a':\widetilde B\to\mathbb P^1$, one has $a\circ\rho=h^k\circ a'$ and
$\deg a\deg\rho=d^k\deg a'$. For any $q\in\rho^{-1}(p)$, composition of local degrees and $e_q(a')\le\deg a'$ give
$
 \frac{e_q(\rho)}{\deg\rho}
 =\frac{e_q(a')\,e_{a'(q)}(h^k)}{e_p(a)\deg\rho}
 \le \deg(a)\left(\frac{d-1}{d}\right)^{\lfloor k/3\rfloor}.
$
Choose $k$ so the right-hand side is less than $1/2$ for the finitely many $C$; this is a rational inequality and the loop terminates. Each fiber above $p$ contains at least three distinct geometric points because the local degrees sum to $\deg\rho$. The fiber lies over $D_{k+2}$. Also, $B$ is not contained in $D_{k+2}$, since $C$ is not contained in $D_2$.

Put $N=k+2$. The inverse image under $\Phi^k$ of the zero-dimensional components of $Z$ is finite. The other points to consider lie on the finitely many curves $B$ just treated. Their geometric singular points may be added to the finite candidates. Over a computed number field of definition for a geometric component $B$ and its normalization, a nonsingular $K$-point of $B$ lifts uniquely to a rational point of the normalization over that field. Let $T$ be the reduced inverse image of the support of $D_N$ on that normalization. It contains at least three geometric points, so $K_{\widetilde B}+T$ has degree at least $2g(\widetilde B)+1$ and is very ample. Spread out the normalization map and the finite divisors outside finitely many computable primes over $S_0$. An admissible point lifts to an integral point relative to $T$ for this enlarged set: reduction into $T$ would imply reduction into $D_N$, and hence into $\Delta$ after $\Phi^N$. Theorem A in dimension one bounds the height of all such points off a computable zero-dimensional subset, using $A=K_{\widetilde B}+T$ and $\varepsilon=1/2$. This works in every genus. Effective Northcott and the finite exceptional subset give a computed finite superset. Filter its images, the isolated points and singular points by the original $S$-condition on $\Phi^N(P)$ and the tests for $E_f,E_g$. This produces exactly the finite set of Theorem 2. No restriction on the original $S$ has been imposed.

## 4. Index bounds and exceptional rows

For every degree $d$ rational map $h$, compute $c_h$ so that $h_{\mathbb P^1}(h(v))\ge d\,h_{\mathbb P^1}(v)-c_h$. For example, solve the homogeneous Bézout identities expressing both coordinate monomials of degree $2d-1$ in the ideal of the two defining forms, and use the coefficient bounds at each place. All $K$-rational predecessors of any fixed point $b\in\mathbb P^1(K)$ have height at most $h_{\mathbb P^1}(b)+c_h/(d-1)$. In a wandering orbit the predecessors up to $b$ are distinct, so their number is bounded by the computable size of a Northcott set.

If $m,n\ge N$, apply the finite statement of Theorem 2 to $P=(f^{m-N}(u),g^{n-N}(w))$. If the terminal coordinates are nonexceptional for their opposite maps, the two predecessor indices $m-N$, $n-N$ end at the coordinates of points in the finite set. Otherwise one terminal index ends at a member of $E_g\cap\mathbb P^1(K)$ or $E_f\cap\mathbb P^1(K)$, respectively, a finite effective target for its own map. Apply the preceding height argument to these finite targets. This gives a uniform $M$ for $\min(m,n)$ and locates every potential exceptional row or column for specified $u,w$.

For each low index whose fixed value is nonexceptional for the other map, (1) shows that some full inverse image of that value has at least three points. Beyond that depth, integrality of an iterate implies integrality of its predecessor relative to these three points, after computing good primes and changing coordinates over a finite extension. Sending the three points to $0,1,\infty$ gives an effective two-term $S$-unit equation, or one can simply use Theorem A on the marked line. The finite possible predecessor targets bound the remaining index by the same height argument. Testing the initial and remaining finite indices at the original $S$ computes the required list.

Exceptional rows can be infinite even under the disjointness hypothesis. Over $\mathbb Q$, take $S=\{\infty\}$, $f(z)=z^2+1$, $g(z)=1+z/(z^2-4)$, and $u=0,w=2$. The critical values of $f^2$ are $1,2,\infty$. The two critical points of $g$ are $2i,-2i$, and the formula
$\operatorname{Im}g(z)=-\operatorname{Im}(z)(|z|^2+4)/|z^2-4|^2$ shows that all critical values of $g^2$ are nonreal. The orbit of $u$ grows as integers. Also $g(2)=\infty$, $g(\infty)=1$, and $g$ is an injective contraction of $[0,1]$ into itself, since $|g'|\le5/9$ there. A contraction has no nontrivial periodic orbit, and injectivity prevents the nonfixed point $1$ from ever reaching a fixed point. Hence $w$ is wandering. For every $m$, $f^m(u)$ is integral relative to $g(w)=\infty$.

The excluded axes can also contain infinitely many genuinely deep points of the surface for every depth $N$. Keep $f(z)=z^2+1$ and replace $g$ by $g_0(z)=z-1/z$. The critical values of $g_0^2$ are $\pm2i,\pm5i/2$, so disjointness still holds. Since $g_0(\infty)=\infty$, every $P=(x,\infty)$ with $x\in\mathbb Z$ has $\Phi^N(P)$ integral relative to the diagonal for all $N$.

## Related Work

- [Corvaja–Sookdeo–Tucker–Zannier, 2012/2015](https://arxiv.org/abs/1201.1313), Theorem 1.1 and §§3–5, establish effective finiteness for one map, excluding powering maps. Their §7 specifies the different-map branch condition and its conditional Vojta proof. Their same-map iteration argument relies on the nesting of the $D_j$; this proof uses multiplicities on the normalization of inverse images instead. Their §5 also records the effective one-variable argument for fixed nonexceptional targets, which goes back to Silverman’s dynamical Siegel theorem. The published §7 expected non-density, rather than the additional finite-list statement here.
- [Matsuzawa and Yasufuku, 2025](https://doi.org/10.1017/S0305004124000392), Theorem 3, use that the asymptotic multiplicity is less than the arithmetic degree to obtain quasi-integral orbit bounds outside a closed exceptional subset. The local estimate (1) is a simple one-dimensional form of this principle. Here a local-degree identity applies it to every normalized component of the inverse image of the exceptional curves.
- [Mello, arXiv:2501.04642v5 (October 2026)](https://arxiv.org/abs/2501.04642v5), Theorems 1.2–1.5, proves sparsity by the subspace theorem for pullbacks with several ample subdivisors in an appropriate position and gives finiteness for projective-line correspondences with enough poles. A single smooth fiber product $D_2$ is not such a sum. [Mello–Yasufuku, arXiv:2604.03745v1 (April 2026)](https://arxiv.org/html/2604.03745v1#S4.Thmtheorem2), Theorem 4.2, give a general conditional semigroup non-density result. Take the semigroup generated by $\Phi^2$, with $\psi_1=\Phi^2$ and divisor $\Delta$; the normal-crossings pullback is $D_2$. Their theorem implies conditional non-density for terminal points in $\Phi^2(X(K))$, which contains every point in a deeper image, with no parity restriction. It does not give the finite-list result off the axes in Theorem 2.
- [Goel, Hexagon:2612.01670v1 (December 2026)](https://hexagonmath.org/2612.01670v1), Theorem 1.2, treats uniform relative integrality for one fixed nonexceptional target. The targets in Theorem 2 move separately along the two orbits. [OpenAI, December 2026, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf) is the arithmetic theorem used in both reductions, not reproved here.

The original smoothness condition is maintained in all statements. The two-map problem without that condition and the pattern of integral indices within an exceptional row are not addressed.

**AI Usage.** OpenAI Dot (Astra 6.3, Max reasoning) proposed the two reductions, derived the inverse-image argument, and drafted the proof.

**AI Reviewers.** A separate OpenAI Dot pass checked both reductions, the deep inverse-image argument, and the infinite-row example. This note has not been formalized in Lean.
