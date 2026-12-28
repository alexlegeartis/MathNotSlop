# A metric-dimension obstruction and an additive bounded-space replacement (2006)

Scott Williams asked for a dimension on metric spaces that is normalized on Euclidean spaces, additive for maximum-metric products, nonincreasing under distance-nonincreasing maps, and invariant under passage to dense subspaces. No such function exists: a distance-nonincreasing map of the real line has dense image in the plane. On nonempty totally bounded spaces, replacing Euclidean-space normalization by normalization on unit cubes gives consistent axioms. A single extended, shift-invariant mean of logarithmic packing growth supplies an explicit dimension satisfying all four.

## Question and scope

[Williams, Question 18, printed p. 396](http://topology.nipissingu.ca/tp/reprints/v31/tp31132.pdf#page=19), posed in March 2006 and published in Vaughan's 2007 collection [vaughan2007](http://topology.nipissingu.ca/tp/reprints/v31/tp31132.pdf#page=19), asks:

> Is there a notion of “dimension” for metric spaces satisfying the following?

The four requirements are normalization $d(\mathbb R^m)=m$, additivity for the maximum-metric product, $d(f(X))\le d(X)$ for each distance-nonincreasing map $f$, and $d(A)=d(X)$ whenever $A\subseteq X$ is dense. It suffices to consider surjective maps in the third requirement. The question concerns metric spaces generally.

## Nonexistence on all metric spaces

Enumerate the rational points of the Euclidean plane as $(q_j)_{j\ge0}$. Put $t_0=0$ and
$$
t_{j+1}=t_j+\max\{1,\|q_{j+1}-q_j\|_2\}.
$$
Let $F:\mathbb R\to\mathbb R^2$ equal $q_0$ on $(-\infty,0]$, and interpolate linearly from $q_j$ to $q_{j+1}$ on $[t_j,t_{j+1}]$. The times tend to infinity, so this is globally defined. The speed on each interval is at most 1; splitting between breakpoints proves that $F$ is globally 1-Lipschitz. Its image $A=F(\mathbb R)$ with the induced metric contains $\mathbb Q^2$ and is therefore dense in $\mathbb R^2$. By normalization and dense invariance, $d(A)=2$. But the surjective distance-nonincreasing map $F:\mathbb R\to A$ gives $d(A)\le d(\mathbb R)=1$, a contradiction. The product axiom was unnecessary.

## A consistent bounded-domain replacement

On all nonempty totally bounded metric spaces one can instead define $D\in[0,\infty]$ normalizing each Euclidean unit cube $[0,1]^m$ to $m$, additive for maximum-metric products, nonincreasing under 1-Lipschitz surjections and invariant under passage to dense subspaces. This replaces the original normalization on unbounded Euclidean spaces.

### An extended mean

Fix a free ultrafilter $\mathcal U$ on the positive integers, so it contains every cofinite set. For nonnegative sequences define
$$
B(a)=\sup_{K\in\mathbb N}\lim_{N\to\mathcal U}\frac1N\sum_{n=1}^N\min\{a_n,K\}.
$$
Each bounded average has a unique ultralimit in $[0,K]$. The mean is monotone, ignores finite prefixes, and is shift invariant because the shifted averages at fixed truncation differ by at most $K/N$. It is positively homogeneous by rescaling the truncation level (using all positive real $K$ gives the same supremum).

The pointwise inequalities
$$
\min(a_n+b_n,K)\le\min(a_n,K)+\min(b_n,K),
$$
$$
\min(a_n,K)+\min(b_n,L)\le\min(a_n+b_n,K+L)
$$
give $B(a+b)=B(a)+B(b)$ after taking bounded ultralimits and the suprema, including infinite values. If $a_n$ has ordinary extended limit $\ell$, its truncated Cesàro averages converge to $\min(\ell,K)$, so $B(a)=\ell$. Also
$$
B((1+1/n)a_n)=B(a).
$$
The factor is at least 1 and eventually at most $1+\eta$ for every $\eta>0$. Monotonicity, homogeneity and ignoring finite prefixes give the equality as $\eta\downarrow0$ when $B(a)$ is finite; the infinite case follows from the lower bound.

### Packing growth

For nonempty totally bounded $X$ let $P_X(r)$ be the largest cardinality of a subset with all distances between distinct points strictly greater than $r>0$. Finitely many sets of diameter at most $r$ cover $X$, so all separated cardinalities are bounded positive integers and their maximum is attained. Put
$$
a_n(X)=\frac{\log_2 P_X(2^{-n})}{n},\qquad D(X)=B(a(X)).
$$

A 1-Lipschitz surjection allows each finite separated set of the image to be lifted pointwise to a separated set of the domain. Hence $D$ cannot increase. If $A$ is dense in $X$, every finite strictly separated set of $X$ can be approximated pointwise in $A$ while preserving its strict inequalities; this includes singletons. Consequently $P_A(r)=P_X(r)$ and $D(A)=D(X)$.

With the maximum metric on $X\times Y$,
$$
P_X(r)P_Y(r)\le P_{X\times Y}(r)\le P_X(r/2)P_Y(r/2).
$$
The lower bound follows from products of separated sets. For the upper, largest strictly $r/2$-separated sets are also maximal and their closed balls of radius $r/2$ cover each factor. Products of these balls cover $X\times Y$ and have maximum-metric diameter at most $r$; each contains at most one member of a strictly $r$-separated set. The product is totally bounded. At $r=2^{-n}$ these inequalities give
$$
a_n(X)+a_n(Y)\le a_n(X\times Y)\le(1+1/n)(a_{n+1}(X)+a_{n+1}(Y)).
$$
The properties of $B$ give $D(X\times Y)=D(X)+D(Y)$, with extended nonnegative values.

For $Q_m=[0,1]^m$ the grid of step $2r$ yields a lower bound $c_mr^{-m}$ on the packing number and a partition into cubes of side at most $r/\sqrt m$ gives an upper bound $C_mr^{-m}$ when $m\ge1$. Thus $a_n(Q_m)\to m$ and $D(Q_m)=m$. For $m=0$ the space is a singleton, with packing number 1. The estimates also apply to the maximum metric.

## Related Work

Logarithmic packing growth is a standard expression of box-counting dimension; see Falconer [falconer2014, Sections 2.2 and 7.1](https://www.wiley-vch.de/en/areas-interest/mathematics-statistics/mathematics-16ma/chaos-fractal-dynamical-systems-16mab/fractal-geometry-978-1-119-94239-9) for standard dimension and product estimates. When box dimension exists, including an infinite limit, $D$ agrees with it. For oscillating growth the construction uses one common mean rather than separate upper or lower limits, and no independence from the chosen ultrafilter is asserted. The negative answer resolves the original question; the bounded-space result is a companion.

## AI Usage

OpenAI Dot developed the dense-curve obstruction and the extended-mean packing-dimension construction.

## AI Reviewers

Independent OpenAI Dot review verified the exact original wording, the complete obstruction, all extended-mean and packing estimates, and scoped prior-art checks. No human peer review or formal verification is claimed.
