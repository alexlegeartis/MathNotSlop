-2.8ex -0.8ex -.2ex 1.45ex .2exThe question For iid random sets and
their Minkowski sums $S_n$, write
$U(K)=\sum_{n\ge1}\mathbb P(S_n\cap K\ne\varnothing)$. Molchanov
[@molchanov Open problem 3.11, p. 229] asks for the limit of $U(tK)/t$
for general compact $K$. His preceding discussion considers singleton
increments and interval targets. We prove failure already in the
singleton case. -2.8ex -0.8ex -.2ex 1.45ex .2exScalar theorem

::: theorem
**Theorem 1**. *Let singleton increments be positive iid random
variables $\xi$ with finite mean $\mu>0$ and law $F$. For every compact
$K\subset(0,\infty)$, $$\limsup_{t\to\infty} U(tK)/t=|K|/\mu.$$ The
limit exists for every such $K$ if and only if $F$ is spread out,
meaning some convolution power has nonzero absolutely continuous part.*
:::

::: proof
*Proof.* Write $R=\sum_{n\ge1}F^{*n}$, so $U(K)=R(K)$ for singleton
increments. The elementary renewal theorem gives $R([0,t])/t\to1/\mu$,
hence $t^{-1}R(t\,\cdot)$ converges vaguely to Lebesgue measure divided
by $\mu$ on $(0,\infty)$. Compactness gives the upper bound by
Portmanteau. For the other direction average over scales and apply
Tonelli and $y=x/t$: $$\frac1T\int_T^{2T}\frac{R(tK)}t\,dt
 =\int_K\frac{R([Ty,2Ty])}{Ty}\,dy
 \longrightarrow |K|/\mu .$$ The equality uses $dt/t=-dy/y$ for a fixed
$x>0$, followed by interchanging the $y$ and $R$ integrals. The
convergence is uniform for $y\in K$ bounded away from zero by the
renewal theorem, which also makes individual endpoint atoms $o(t)$. Thus
limsup attains the upper bound.

For spread-out $F$, the classical Stone decomposition (e.g. [@asmussen
Chapter VII, Theorem 1.1]) expresses the renewal measure as a finite
measure and a bounded continuous density tending to $1/\mu$. Integration
over $tK$ gives convergence. Conversely if $F$ is not spread out, all
its convolution powers are singular. There exists a Lebesgue-null Borel
set $B$ supporting every such power. Choose a compact positive-measure
set $K\subset [1,2]\setminus\bigcup_{m\ge1}m^{-1}B$, possible by inner
regularity. Then $R(mK)=0$ for all positive integers $m$, whereas the
limsup is $|K|/\mu>0$. This proves necessity and nonconvergence, for
example when $\xi$ equals $1$ or $\sqrt2$ with equal probabilities. ◻
:::

-2.8ex -0.8ex -.2ex 1.45ex .2exEven spread-out planar increments do not
suffice Let $\xi\sim N((1,0),I_2)$ and take singleton increments. Set
$\sigma_j=2^{-j^3}$ for $j\ge2$ and
$$C=\{0\}\cup\bigcup_{j\ge2}\{y:\sigma_j/j\le|y|\le j\sigma_j\},
 \qquad K=([1,2]\times C)\cup(\{1\}\times[-2\sigma_2,2\sigma_2]).$$ The
symmetric bands accumulate only at zero, so $C$ and $K$ are compact. The
vertical segment joins all horizontal strips; $K$ is path-connected and
has nonempty interior. The segment alone has zero hitting probability at
each positive time because the first coordinate is absolutely
continuous.

The two coordinates of $S_n/t$ are independent, with first coordinate
mean $n/t$ and both variances $n/t^2$. For $n/t\in[1/2,3]$, at
$t_j=\sigma_j^{-2}$ the standard deviation of the second coordinate is
comparable to $\sigma_j$, and the band with index $j$ has probability
tending uniformly to one. By contrast at
$t'_j=(\sigma_j\sigma_{j+1})^{-1}$ its standard deviation is comparable
to $\tau_j=\sqrt{\sigma_j\sigma_{j+1}}$. Membership in $C$ requires
either $|y|\le(j+1)\sigma_{j+1}$ or $|y|\ge\sigma_j/j$, both with
probabilities tending uniformly to zero by lacunarity.

For fixed $s>0$ away from $1,2$, the first coordinate at
$n=\lceil ts\rceil$ lies in $[1,2]$ with probability tending to
$1_{(1,2)}(s)$. Integrate the joint probabilities as a step function of
$s$ by dominated convergence over $0<s\le4$. The remaining tail for
$n>4t$ is bounded by $\mathbb P(S_n^{(1)}\le2t)\le e^{-n/8}$, so its
normalized sum vanishes. Thus along $t_j$ the normalized hitting sum
tends to one, along $t'_j$ it tends to zero. The global limsup is at
most one by the same domination using only the first coordinate. This
answers the original general-compact question negatively even for
spread-out Gaussian increments, in contrast to the scalar theorem. We do
not claim a full positive theorem for arbitrary random sets or all
compact targets with other additional regularity. -2.8ex -0.8ex -.2ex
1.45ex .2ex\*AI Usage OpenAI Dot developed the scalar scale-averaging
and planar lacunary-band arguments. -2.8ex -0.8ex -.2ex 1.45ex .2ex\*AI
Reviewers Independent mathematical and source review checked the
original question, Stone decomposition, averaging identity and Gaussian
tail estimates.
