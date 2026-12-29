# Original question

For convex bodies $K\subseteq L\subset\mathbf R^d$, [Rademacher (2010 preprint; 2012 journal)](https://arxiv.org/pdf/1008.3944v1#page=15) observed that $V_{n+1}(K)\le V_{n+1}(L)$ holds for sufficiently large $n$, with a threshold possibly depending on both bodies. He then asked:

> Can one choose $n_0$ so that it may depend on $d$ but is independent of $K$ and $L$? — [Rademacher, §4(1), p. 15 (2010); journal version p. 88 (2012)](https://arxiv.org/pdf/1008.3944v1#page=15).

Rademacher credits Meckes and Reitzner for the broader random-polytope monotonicity problem. The dimension-only question was explicitly reposed by [Kunis, Reichenwallner and Reitzner (2016), p. 2](https://arxiv.org/pdf/1612.01893v1#page=2) and [Beermann and Reitzner (2017), §2, p. 1](https://arxiv.org/pdf/1706.08342v1#page=1). We prove it, with strict inequality for every proper inclusion.

**Theorem 1**. *For every $d\ge1$ there is a computable integer $N(d)$ such that $V_n(K)<V_n(L)$ for any full-dimensional compact convex $K\subsetneq L\subset\mathbf R^d$ and $n\ge N(d)$.*



# An exterior point gives a uniform gain

Write $V_n(K;x)$ for the expected hull volume of $n-1$ independent uniform points of $K$ and the fixed point $x$. We show that for $n\ge2d+2$, $$\label{anchor}
 V_n(K;x)-V_{n-1}(K)\ge c_d |K|/n
 \qquad(x\notin\operatorname{int}K)$$ with a positive constant $c_d$ depending only on $d$.

Choose an affine depth $s$ with $s\ge0$ on $K$, $\min_Ks=0$ and $s(x)\le0$, using a support or separating plane. Take a cap $C=\{y\in K:s(y)\le h\}$ of volume $|K|/n$, and choose $y\in K$ at depth $h$. The convex body $C'=\frac34 y+\frac14 C$ is contained in $C$, has volume $4^{-d}|K|/n$, and lies at depths between $3h/4$ and $h$.

Choose $q_1,\ldots,q_d\in C'$ maximizing $D=|\det(q_1-x,\ldots,q_d-x)|$. Since $C'$ is full dimensional, $D>0$. The coordinates of any $z-x$, $z\in C'$, in these columns belong to $[-1,1]$ by Cramer’s rule and maximality. Thus $|C'|\le2^d D$. Let $e=1/(4d)$ and $A_i=(1-e)q_i+e C'$. For arbitrary $q_i'\in A_i$, the absolute determinant of the columns $q_i'-x$ is at least $\big[2(1-e)^d-1\big]D\ge D/2$: in the multilinear expansion the original term has weight $(1-e)^d$, and the remaining determinants have absolute value at most $D$. Consequently any choices in these $A_i$ give an $x$-anchored simplex of volume at least $|C'|/(2^{d+1}d!)$.

With probability at least $(1-1/n)^{n-1}\ge\exp(-1)$, none of the $n-1$ sampled points lies at depth $s<h/2$. Conditionally they are still independent and uniform on the complement. Divide the trials into $d$ disjoint blocks with at least $\lfloor(n-1)/d\rfloor\ge n/(4d)$ trials each, discarding the remainder. Require a point in $A_i$ from block $i$. As $|A_i|/|K|=(e/4)^d/n$, the conditional probability of all requirements is at least $$b_d=\left[1-\exp\big(- (e/4)^d/(4d)\big)\right]^d>0.$$ On this event the original hull lies in $\{s\ge h/2\}$. The selected simplex, scaled by $1/2$ about $x$, lies in $\{s\le h/2\}$ because $s(x)\le0$. It contributes its whole volume up to a null hyperplane to the hull gain. This proves <a href="#anchor" data-reference-type="eqref" data-reference="anchor">[anchor]</a> with $c_d=\exp(-1)b_d\,4^{-d}2^{-2d-1}/d!$, uniformly even when $x$ is arbitrarily far outside $K$.

# An ordinary added point has uniformly smaller gain

For any $z\in K$ and a sample of $n$ points, let $J_z$ be the set of indices whose deletion removes $z$ from the hull, empty if the full hull does not contain $z$. Carathéodory’s theorem gives $|J_z|\le d+1$: any subsample of at most $d+1$ points witnessing coverage contains all essential indices. If both disjoint sample halves cover $z$, there are no essential indices. Thus, with $m=\lfloor n/2\rfloor$, exchangeability and the union bound imply $$\Pr(z\in P_n\setminus P_{n-1})
 =\frac{\mathbf E|J_z|}{n}
 \le\frac{2(d+1)}n\Pr(z\notin P_m).$$ Integrating over $K$ gives $$\label{ordinary}
 V_n(K)-V_{n-1}(K)
 \le\frac{2(d+1)}n\bigl(|K|-V_m(K)\bigr).$$

The relative missing volume tends to zero uniformly in $K$ in each dimension. To see this explicitly, apply John’s ellipsoid theorem (John 1948) and affine invariance to normalize $B\subset K\subset dB$, where $B$ is the unit ball. Fix $0<\delta<1/2$. For any unit normal $u$, a support cap of depth $\delta$ contains the ball $(1-\eta)y+\eta B$, where $y$ is a support point and $\eta=\delta/(d+1)$. Indeed the depth of its points is at most $\eta(h_K(u)+1)\le\delta$. The ball’s relative volume is at least $p_d=(\eta/d)^d$. A Euclidean $\delta/(2d)$-net of the unit sphere can be chosen of cardinality $M\le(1+4d/\delta)^d$ by a maximal separated packing. With probability at least $1-M(1-p_d)^m$, all its caps are hit. The support functions of $P_m,K$ are $d$-Lipschitz on the sphere, so the support deficit is at most $2\delta$ in all directions. As $h_K\ge1$, this implies $(1-2\delta)K\subseteq P_m$. Therefore $$(|K|-V_m(K))/|K|
 \le1-(1-2\delta)^d+M(1-p_d)^m .$$ Choose $\delta$ small and then $N(d)\ge2d+2$ large so the last bound is at most $c_d/[4(d+1)]$ for every $n\ge N(d)$ and $m=\lfloor n/2\rfloor$. This gives a computable threshold and, by <a href="#anchor" data-reference-type="eqref" data-reference="anchor">[anchor]</a> and <a href="#ordinary" data-reference-type="eqref" data-reference="ordinary">[ordinary]</a>, $$\label{replacement}
 V_n(K;x)-V_n(K)\ge c_d |K|/(2n)
 \qquad(x\notin\operatorname{int}K).$$

# From one replacement to all inclusions

Fix $n\ge N(d)$ and let $K\subsetneq L$ with $\varepsilon=|L\setminus K|/|L|>0$. For $n$ uniform $L$-samples, conditional on all being in $K$ the mean is $V_n(K)$. Conditional on exactly one outside, it is larger by at least the quantity in <a href="#replacement" data-reference-type="eqref" data-reference="replacement">[replacement]</a>. The event of at least two outside has probability at most $\binom n2\varepsilon^2$, and its loss relative to $V_n(K)$ is at most $|K|$. Therefore $$V_n(L)-V_n(K)\ge |K|
 \left[\frac{c_d}{2}\varepsilon(1-\varepsilon)^{n-1}
            -\binom n2\varepsilon^2\right]>0$$ for all sufficiently small $\varepsilon>0$, uniformly in $K,L$ at fixed $d,n$.

For general inclusion join $K,L$ by the bodies $K_t=(1-t)K+tL$, $0\le t\le1$. Their support functions interpolate linearly, so they are strictly nested and their volumes strictly increase continuously. A finite partition of the time interval makes the relative volume change in each step less than the preceding uniform threshold. Apply the local comparison along this chain.

# Related work

Rademacher (Rademacher 2012) and Kunis et al. (Kunis, Reichenwallner, and Reitzner 2016) establish obstructions for small samples under body inclusion, which our eventual result does not contradict. Rademacher’s general Crofton first-variation formula ([2010 preprint, Proposition 16, p. 14](https://arxiv.org/pdf/1008.3944v1#page=14)) also gives the underlying boundary conditional comparison. The present proof obtains a uniform strict exterior-point advantage and derives global inclusion monotonicity by a direct finite-mixture argument. Monotonicity in sample size for a *fixed* body is a different question; the volume then increases by inclusion of the sample hulls, and expected vertex counts require other arguments. We do not determine the smallest dimension-dependent threshold.

# AI Usage

OpenAI Dot developed the cap-anchored determinant comparison, the essential-sample deletion bound, and the argument from local volume changes to arbitrary nested convex bodies.

# AI Reviewers

An independent OpenAI research agent checked the original scope, exterior-anchor construction, essential-index bound, uniform John-net estimate and inclusion-chain comparison, and screened for prior answers to the uniform question.





Beermann, Mareen, and Matthias Reitzner. 2017. “Monotonicity of Functionals of Random Polytopes.” <https://arxiv.org/abs/1706.08342>.





John, Fritz. 1948. “Extremum Problems with Inequalities as Subsidiary Conditions.” In *Studies and Essays Presented to r. Courant on His 60th Birthday*, 187–204. New York: Interscience.





Kunis, Stefan, Benjamin Reichenwallner, and Matthias Reitzner. 2016. “Monotonicity of the Sample Range of 3D Data: Moments of Volumes of Random Tetrahedra.” <https://arxiv.org/abs/1612.01893>.





Rademacher, Luis. 2012. “On the Monotonicity of the Expected Volume of a Random Simplex.” *Mathematika* 58 (1): 77–91. [DOI](https://doi.org/10.1112/S0025579311002063); [arXiv:1008.3944v1](https://arxiv.org/abs/1008.3944v1).




