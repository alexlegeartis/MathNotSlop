# Higher powers from two fixed blocks (1976), conditional on truncated Vojta

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 153

Alexey Kravatskiy. Research led by OpenAI Dot. First published 15 December 2026; revised 2 January 2027.

## Abstract

Assuming the truncated Vojta inequality, we prove that for two fixed lengths at least three, only finitely many disjoint pairs of consecutive positive-integer blocks have product a perfect power of exponent at least three, even when the exponent varies. This treats a restricted higher-power case of Erdős and Graham's 1976 question. More strongly, the radical of the product exceeds the cube-root threshold by a fixed positive exponent for all sufficiently large products. We do not independently establish the assumed Vojta inequality.

Erdős and Graham [4, p. 337] asked about products of disjoint consecutive-integer blocks that are squares or higher powers; their example concerns squares with block lengths at least three. Bauer and Bennett [2, introduction] discuss a formulation with lengths at least four, and [Theorem 2.1](https://personal.math.ubc.ca/~bennett/Erdos-Graham.pdf#page=2) gives infinite families of square products for two blocks of length three. Here exactly two lengths are fixed, and we study exponents at least three. We make an explicit conditional deduction, not an unconditional resolution of the general question.

For integers $k,l\ge3$, let $U\ge k$ and $V\ge l$ be integer endpoints of disjoint blocks $\{U-k+1,\ldots,U\}$ and $\{V-l+1,\ldots,V\}$. Define

$$
 F_j(T)=\prod_{a=0}^{j-1}(T-a),\qquad
 P=F_k(U)F_l(V),\qquad \operatorname{rad}(P)=\prod_{\substack{p\mid P\\p\ {\rm prime}}}p.
$$

We assume the truncated height inequality in OpenAI [6, Theorem A], only for rational points on the two projective varieties used below.

**Theorem 1.** Assume the truncated Vojta inequality. For every fixed $k,l\ge3$, there are $\delta>0$ and $N$, depending on these lengths, such that every admissible pair with $P\ge N$ satisfies

$$
 \operatorname{rad}(P)>P^{1/3+\delta}.
$$

In particular only finitely many such pairs have all prime exponents at least three, and hence only finitely many have $P=z^e$ for integers $z>1$ and $e\ge3$.

The claim allows either order of the blocks. No numerical cutoff, bound uniform in their lengths, square result or result for an arbitrary number of blocks is asserted.

**Proof.** *Exceptional curves.*
If the radical bound fails, choosing positive exponents tending to zero and cutoffs tending to infinity gives an admissible sequence with $P\to\infty$ and

$$
\tag{1}
 \limsup\frac{\log\operatorname{rad}(P)}{\log P}\le\frac13.
$$

For $0\le a\le k-1$ and $U\ge k$, we have $U/k\le U-a\le U$, and similarly for $V$. Thus

$$
\tag{2}
 \log P=k\log U+l\log V+O_{k,l}(1).
$$

Our assumed input [6, Theorem A], specialized to rational points on a smooth projective integral variety $W/\mathbf Q$, a reduced divisor $D$ with geometric normal crossings and an ample line bundle $A$, says that for each positive rational $\epsilon$,

$$
\tag{3}
 h_{K_W+D}(u)\le N^{(1)}(D,u)+\epsilon h_A(u)+O(1)
$$

outside a proper closed subset. The heights are logarithmic; the discriminant term vanishes over $\mathbf Q$, and each contact prime outside a fixed finite set counts once, even at a crossing.

On $\mathbf P^1\times\mathbf P^1$ use the reduced divisor formed by the vertical fibers over $0,\ldots,k-1,\infty$ and horizontal fibers over $0,\ldots,l-1,\infty$. It has simple normal crossings and the log canonical bundle has bidegree $(k-1,l-1)$. Integral $U,V$ never reduce to infinity at good primes, and each other contact prime divides $P$. With $A=\mathcal O(1,1)$ and $\epsilon=1/4$, (3) and (2) give, off the exceptional locus,

$$
\begin{split}
 \log\operatorname{rad}(P)&\ge(k-5/4)\log U+(l-5/4)\log V-O(1)\\
 &\ge(7/12)\log P-O(1).
\end{split}
$$

By (1), all sufficiently late points lie on the zero set of a nonzero polynomial in $\mathbf Q[U,V]$. Some geometric curve component contains a subsequence escaping every bounded box, since $P\to\infty$. A component not defined over $\mathbf Q$ meets a distinct Galois conjugate at every rational point, so can contain only finitely many such points. Discard singularities and component intersections.

Siegel's theorem, as recalled by Alvanos, Bilu and Poulakis [1, Theorems 1.1–1.2], gives genus zero and at most two geometric points at infinity on the smooth projective normalization of this curve. A smooth rational point identifies the normalization with $\mathbf P^1$. Thus there are rational functions $X,Y\in\mathbf Q(t)$ generating the function field, with $U=X(t),V=Y(t)$ along the subsequence. Write $m=\deg X$, $n=\deg Y$, with constants of degree zero. They are not both zero, and their pole union has at most two points. Height functoriality [5, Theorem B.2.5] (see also [Silverman, p. 39](https://www.math.brown.edu/johsilve/Presentations/MAGNTS2019.pdf#page=39)) and (2) give

$$
\tag{4}
 \log P=(km+ln)h(t)+O(1).
$$

Here $h(t)=\log\max(|a|,b)$ for $t=a/b$ in reduced form with $b>0$. In particular $h(t)\to\infty$.

*Degree saturation.*
Let $D$ now be the reduced union of $X^{-1}(\{0,\ldots,k-1,\infty\})$ and $Y^{-1}(\{0,\ldots,l-1,\infty\})$. No cancellation between the factors is performed. A constant map at an admissible integer value contributes nothing. Let $d$ be the number of geometric points of $D$. Away from finitely many primes the rational maps have good reduction. Integral evaluations exclude pole contact there, and every remaining contact with $D$ gives a prime dividing $P$. Hence $N^{(1)}(D,t)\le\log\operatorname{rad}(P)+O(1)$. Apply (3) on $\mathbf P^1$ with $A=\mathcal O(1)$ and this divisor, whose log canonical degree is $d-2$. Its finite exceptional set is eventually avoided since $h(t)\to\infty$. Divide by $h(t)$, use (1) and (4), then let $\epsilon\downarrow0$ through positive rationals. We obtain

$$
 d-2\le(km+ln)/3.
$$

For a nonconstant rational map of degree $m$, each fiber has total local degree $m$. On the sphere, Riemann–Hurwitz bounds the sum of excess local degrees by $2m-2$ (see [3, pp. 3–4]). The inverse images of $k+1$ distinct values therefore contain at least $(k-1)m+2$ points. Equality means that all ramification lies over those values. Apply this to $X$ and similarly to $Y$; constants contribute a zero lower bound since the other map is nonconstant and $d\ge2$. Hence

$$
 (k-1)m,\ (l-1)n\le d-2\le(km+ln)/3.
$$

Since $k/(k-1),l/(l-1)\le3/2$, the chain

$$
 km+ln\le\tfrac32((k-1)m+(l-1)n)
       \le3(d-2)\le km+ln
$$

is an equality throughout. As $m,n$ are not both zero, this forces $m,n>0$, $k=l=3$ and $m=n$. Both marked inverse images equal $D$ and both maps ramify only over the marked values.

*The common pole set.*
Ordinary integrality over $\mathbf Q$, with no finite primes inverted, is crucial. By the classification of Alvanos, Bilu and Poulakis [1, Theorem 1.2], the pole union consists of one rational point or a real-quadratic conjugate pair. The exclusion of two rational poles can be seen directly: send them to $0,\infty$ by a rational change of parameter. Both rational maps become Laurent polynomials. For one with a pole at infinity, clear the fixed coefficient denominators and then a power of $t$ in its equation with an integer value. The resulting integer polynomial in $t$ has fixed nonzero leading coefficient, so the rational root theorem bounds the denominator of $t$. A map with a pole at zero similarly bounds the denominator of $1/t$. These bounds leave only finitely many reduced rational parameters, a contradiction. Both maps have at least one pole and are defined over $\mathbf Q$. Thus each has the full pole set, with uniform local degrees by Galois invariance. The two local degrees coincide because $m=n$.

In the different problem of equal prime supports, Venkat [10, Proposition D.1, pp. 33–34] shows that two unramified coverings of punctured spheres with the same distinguished pole set and uniform pole orders have joint image on a plane curve of degree at most two. The paragraph following that proposition also records precisely the ordinary-integrality pole condition above. Our maps restrict to such coverings; the argument below gives a direct diagonal obstruction for the saturated length-three case, without invoking the conic conclusion.

*Rational differentials.*
Set $F(T)=T(T-1)(T-2)$ and consider

$$
 \omega_X=\frac{dX}{F(X)},\qquad \omega_Y=\frac{dY}{F(Y)}.
$$

The base differential $dT/F(T)$ has simple poles over $0,1,2$ with residues $1/2,-1,1/2$, a zero of order one at infinity, and no other zero or pole. In local coordinates [3, p. 3, Definition 2.7], a covering of degree $e$ has the form $w=z^e$. Thus a differential of order $r$ pulls back with order $er+e-1$, and a simple-pole residue is multiplied by $e$. The pullback is nonzero for a nonconstant map in characteristic zero. Therefore the two pulled-back divisors coincide: simple poles at marked points outside the common pole set, zeros of order $2e-1$ at the common poles of local degree $e$, and nothing else. Their ratio, a rational function over $\mathbf Q$ without zeros or poles, is a nonzero constant $c\in\mathbf Q$.

The total absolute residue sum of either differential is $2m$, since each fiber of a degree-$m$ map has total local degree $m$ and

$$
 m\left(\tfrac12+1+\tfrac12\right)=2m.
$$

Since residues scale by $c$, the identity $\omega_X=c\omega_Y$ implies $|c|=1$.

It remains to exclude both signs. The rational function

$$
 R(T)=\frac{T(T-2)}{(T-1)^2}=1-\frac{1}{(T-1)^2}
$$

satisfies $dR/R=2\,dT/F(T)$ by differentiation. If $c=1$, the rational function $R(X)/R(Y)$ has derivative zero; if $c=-1$, the same holds for $R(X)R(Y)$. Both assertions follow from the logarithmic derivative identity. In characteristic zero a rational function with zero derivative is constant: for coprime nonzero numerator and denominator $p,q$, the equation $p'q=pq'$ forces $p\mid p'$ and $q\mid q'$, so both are constant. The zero function is already constant.

At a common pole of $X,Y$, both $R(X)$ and $R(Y)$ extend regularly with value $1$, so in either case the constant is $1$. Yet for every admissible integer pair $U,V\ge3$ we have $0<R(U),R(V)<1$. This excludes the product identity. The quotient identity gives $(U-1)^2=(V-1)^2$, hence $U=V$ by positivity. Equal lengths then give identical blocks, contrary to disjointness. This proves the claimed radical growth bound.

Finally, if every prime divisor has exponent at least three, then $\operatorname{rad}(P)^3\le P$, contradicting the bound for $P\ge N$. Every factor is a positive integer at most $P$, so bounded $P$ permits only finitely many endpoints. A perfect power of any exponent $e\ge3$ satisfies the same divisibility condition. $\square$

## Related work

Skałba's 2003 constructions [7] permit the number of blocks to vary. His later paper [8] has a closely related title, but its full statement was unavailable to this review. We make no claim of historical firstness, in particular relative to that paper. Venkat's earlier geometric covering result and the ordinary-integrality classification are credited above. The proof here treats only two individually fixed lengths and the cube-full or higher-power condition, assuming (3).

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/707d1754c460e6d166ca0f52963fbf7d4912f62c/results/number-theory/higher-powers-two-blocks/lean) verifies the stated conditional theorem with ten explicit input propositions. Two are specializations of the assumed inequality (3): the grid inequality with a nonzero polynomial exceptional locus and the curve inequality for the actual reduced marked divisor. A finite exceptional set on $\mathbf P^1(\mathbf Q)$ is absorbed in its additive constant; real positive errors follow by choosing smaller rational errors, since $h(t)\ge0$. The other eight inputs are classical: Siegel's rational parametrization and ordinary-integrality pole law [1, Theorems 1.1–1.2]; height functoriality [5, Theorem B.2.5]; Riemann–Hurwitz with local-degree fiber sums and the pullback order, residue and nonvanishing laws [3, pp. 3–4]; constancy of a rational function without zeros or poles and residue linearity ([9, [Tag 0366](https://stacks.math.columbia.edu/tag/0366), Lemma 33.9.3(7)]); the rational derivative product, subtraction and reciprocal laws and its constant kernel; and regular local evaluation, including reciprocal vanishing at a pole (see [9, Tag 0BXX, Lemmas 53.2.1–2, and Lemma 33.43.8]). These are hypotheses, not a proof of the Vojta input or of the classical infrastructure. The actual blocks, degree saturation, equality of local pole degrees, base differential, residue comparison, both-sign identities and finiteness consequences are verified under them.

The upstream [OpenAI formalization catalogue](https://github.com/openai/math/blob/main/lean/formalization.yaml) reports solver correctness declarations associated with its Theorem A. Those declarations are not imported or independently replayed here. The present verification is relative to that theorem; it does not certify its upstream proof or claim priority for a Lean formalization of it.

## AI Usage

OpenAI Dot developed the argument and its Lean formalization. The revision replaces the earlier real-branch argument by a rational logarithmic derivative, treating both signs.

## AI Reviewers

A separate OpenAI Dot review reconstructed the matched proof, checked the source scope and the ten premise interfaces, and independently replayed all fourteen exact Lean modules. This is AI review.

## Revision history

Compared with the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/number-theory/higher-powers-two-blocks/note.pdf), the title, abstract and statement now make the conditional boundary explicit. The rational rigidity argument matches the formal proof, and the precise antecedents and verification limits are recorded. The fixed-two-length mathematical conclusion is unchanged.

## References

[1] Paraskevas Alvanos, Yuri Bilu, and Dimitrios Poulakis. Characterizing algebraic curves with infinitely many integral points. *International Journal of Number Theory*, 5(4):585–590, 2009.
[DOI 10.1142/S1793042109002274](https://doi.org/10.1142/S1793042109002274) · [arXiv:0907.2097v1](https://arxiv.org/abs/0907.2097v1)

[2] Mark Bauer and Michael A. Bennett. On a question of Erdős and Graham. *L'Enseignement Mathématique*, 53(3–4):259–264, 2007.
[DOI 10.5169/seals-109547](https://doi.org/10.5169/seals-109547)

[3] Aaron Bertram. [Riemann Surfaces and Graphs: Meromorphic Functions and Meromorphic Differentials](https://www.math.utah.edu/~bertram/6180/Meromorphic.pdf#page=3). Math 6180 lecture notes, University of Utah.

[4] Paul Erdős and Ronald L. Graham. [On products of factorials](https://users.renyi.hu/~p_erdos/1976-25.pdf#page=1). *Bulletin of the Institute of Mathematics, Academia Sinica*, 4:337–355, 1976.

[5] Marc Hindry and Joseph H. Silverman. *Diophantine Geometry: An Introduction*, volume 201 of *Graduate Texts in Mathematics*. Springer, 2000.
[DOI 10.1007/978-1-4612-1210-2](https://doi.org/10.1007/978-1-4612-1210-2)

[6] OpenAI. [Vojta's conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L221-L269). Preprint of 11 December 2026.

[7] M. Skałba. Products of disjoint blocks of consecutive integers which are powers. *Colloquium Mathematicum*, 98(1):1–3, 2003.
[DOI 10.4064/cm98-1-1](https://doi.org/10.4064/cm98-1-1)

[8] M. Skałba. Products of disjoint blocks of integers being high powers. *International Journal of Number Theory*, 15(1):85–88, 2019.
[DOI 10.1142/S1793042118501749](https://doi.org/10.1142/S1793042118501749)

[9] The Stacks Project Authors. [The Stacks Project](https://stacks.math.columbia.edu/tag/0BXX). Tags 0BXX and 0366 and Lemma 33.43.8.

[10] Sunay Venkat. [Equal prime divisors in disjoint blocks of consecutive integers](https://hexagonmath.org/pdf/2611.00599v1#page=33). Hexagon preprint 2611.00599v1, 2026.
