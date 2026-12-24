-2.8ex -0.8ex -.2ex 1.45ex .2exThe question Let $f:X\to X$ be continuous
on a compact metric space. Write $RR_\varepsilon(f)$ for the set of
points $x$ for which some integer $N\ge1$ satisfies
$d(f^{kN}(x),x)<\varepsilon$ for every $k\ge1$. The intersection over
positive $\varepsilon$ is the set $RR(f)$ of regularly recurrent points.
Méndez [@mendez Question 3.1, p. 288] asks whether density of $RR(f)$
and density of $RR_\varepsilon(f)$ for all $\varepsilon>0$ are
equivalent. The forward direction is immediate; the reverse fails
strongly.

::: theorem
**Theorem 1**. *There is a compact connected metrizable space $X$ and a
homeomorphism $f$ with $RR(f)=\varnothing$, but $RR_\varepsilon(f)$
dense in $X$ for every $\varepsilon>0$. In addition, the induced map on
the hyperspace of nonempty compact subsets has dense periodic points.*
:::

::: proof
*Proof.* Let $\mathbb T=\mathbb R/\mathbb Z$ and enumerate its rational
points $r_1,r_2,\ldots$. Fix an irrational $s\in\mathbb T$. For each
$j\ge1$ choose an orientation-preserving circle homeomorphism $h_j$
carrying $r_j$ to $s$ and the remaining rational points bijectively onto
all rational points. Such a homeomorphism exists by cutting the domain
circle at $r_j$ and the target circle at $s$: the two countable dense
ordered sets in the resulting open intervals are order-isomorphic by the
back-and-forth construction, and an increasing bijection on these dense
sets extends uniquely to a homeomorphism of the closed cut intervals
with endpoints identified.

Take $X=\mathbb T\times\prod_{j\ge0}\mathbb T$ with its product metric
$$d((t,z),(t',z'))=\rho(t,t')+\sum_{j\ge0}2^{-j-1}\rho(z_j,z'_j),$$
where $\rho$ is circular distance, bounded by $1/2$. This is compact,
connected and metrizable. Define
$$f(t,z_0,z_1,\ldots)=(t,z_0+t,z_1+h_1(t),z_2+h_2(t),\ldots).$$
Continuity and the inverse obtained by subtracting the same translations
make $f$ a homeomorphism.

For every $t$, some translation is irrational: if $t$ is irrational this
is the zeroth coordinate; otherwise $t=r_j$ and $h_j(t)=s$. For every
positive integer $N$, the multiples of this irrational translation by
$N$ are dense on its circle. Thus a fixed positive neighborhood of any
point (determined by this single coordinate) fails the required
recurrence condition for every $N$. In particular $RR(f)=\varnothing$.

Fix $\varepsilon>0$ and choose $m$ such that $2^{-m-2}<\varepsilon$. The
rational $t$ avoiding the finite set $r_1,\ldots,r_m$ are dense. For
each such $t$, the first $m+1$ translation coordinates
$t,h_1(t),\ldots,h_m(t)$ are rational. Their common denominator $N$
fixes those coordinates at every $kN$, and the metric tail is at most
$2^{-m-2}$. All points in these dense fibers therefore belong to
$RR_\varepsilon(f)$.

For the last assertion, fix such a parameter $t$ and fixed values
$z_0,\ldots,z_m$, keeping the remaining coordinates arbitrary. The
resulting compact subtorus is $f^N$-invariant and has diameter at most
$2^{-m-2}$. These subtori can approximate any singleton arbitrarily well
in Hausdorff distance. Finite unions of them are periodic under the
induced map, by taking common multiples of their periods, and finite
sets are dense in the hyperspace. Hence its periodic points are dense. ◻
:::

#### Scope.

This disproves the exact equivalence in Question 3.1; it also gives the
hyperspace-density consequence of the source's Theorem 2.6 directly. The
question restricted to arc-like continua in the same paper is not part
of this result. Prior examples with dense hyperspace periodic points and
nondense individual periodic points do not by themselves establish the
absence of regular recurrence. A limited priority search found no exact
later answer to Question 3.1; later results on finite symmetric products
are distinct.

#### AI Usage.

OpenAI Dot developed the skew-translation construction.

#### AI Reviewers.

Independent mathematical and primary-source review checked the original
equivalence, circle homeomorphisms and uniform tail recurrence.
