# Squarefree portraits of rational maps over number fields

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

For a wandering point, a prime gives a squarefree portrait $(m,n)$ if the reduced orbit has exact preperiod $m$ and exact period $n$, and the affine difference of the two coincident iterates has valuation one. Using OpenAI's effective truncated Vojta inequality, we prove an asymptotic formula for the logarithmic weight of these primes. It holds uniformly in the starting point and in both indices, including the cases when one index is fixed. Two tests on inverse trees at depth five characterize existence outside a computable rectangle uniform in the starting point. Inside it the remaining exceptions can be determined for each given starting point. In particular the number-field conclusion of Ghioca, Nguyen and Tucker follows with an effective exceptional set. For the affine valuation, a periodic point at infinity can contribute even if no finite periodic point qualifies. The map $z\mapsto z+1/z$ gives an additional infinite family of portraits.

## 1. The two tests

Let $K$ be a number field, $\phi\in K(z)$ of degree $d\ge2$, and $S$ a finite set of places containing the infinite places and all places of bad reduction. Let $\alpha\in\mathbb P^1(K)$ be wandering, that is, its forward orbit $x_j=\phi^j(\alpha)$ has no repetitions. Write $H=\widehat h_\phi(\alpha)$ for the absolute logarithmic canonical height. For a finite place $p$ write $q_p=\#\kappa(p)$, $w_p=\log(q_p)/[K:\mathbb Q]$ and normalize $v_p$ to have value group $\mathbb Z$. A bar denotes reduction at $p$.

For $m\ge0$ and $n\ge1$, assume that $x_m$ and $x_{m+n}$ are finite over $K$. We use the definition of Ghioca, Nguyen and Tucker [1, Definition 1.1]. A prime $p\notin S$ gives the squarefree portrait $(m,n)$ if the reduction of $\alpha$ has exact preperiod $m$ and exact period $n$, and
$$
 v_p(x_{m+n}-x_m)=1.
$$
Let $W_{m,n}$ be the sum of $w_p$ over all such primes. The affine difference is essential: we do not require the two reductions to be finite. When an endpoint is infinite over $K$, the affine portrait is undefined and we exclude the pair.

Write $e_f(z)$ for the local degree of a rational map $f$ at $z$. All points in the next two tests are taken over $\overline K$. For $j\ge1$ put:

* $U_{m,j}$ consists of $z$ with $\phi^j(z)=x_m$ and $e_{\phi^j}(z)=1$. If $m>0$, also require $\phi^{j-1}(z)\ne x_{m-1}$.
* Let $B_n$ consist of points $\beta$ of exact period $n$ that are simple zeros of the rational function $G_n(z)=\phi^n(z)-z$ on $\mathbb P^1$, including a possible zero at infinity. The set $V_{n,j}$ consists of $z$ with $\beta=\phi^j(z)\in B_n$, $e_{\phi^j}(z)=1$ and $\phi^{j-1}(z)\ne\phi^{n-1}(\beta)$.

The two exclusions remove, respectively, the actual predecessor on the starting orbit and the unique cyclic predecessor. Define
$$
 a_m=\lim_{j\to\infty}\frac{|U_{m,j}|}{d^j},\qquad
 b_n=\lim_{j\to\infty}\frac{|V_{n,j}|}{d^{n+j}},\qquad c=1-\frac1d.
$$

**Theorem 1.** The coefficients $a_m,b_n$ are computable rational numbers. Using Theorem A of [2], we obtain
$$
 \frac{W_{m,n}}{d^{m+n}H}=\frac{a_m b_n}{c}+o(1).
$$
The error tends effectively to zero as $m+n\to\infty$, uniformly over all wandering $\alpha\in\mathbb P^1(K)$ and all finite-endpoint pairs. There are computable integers $M,N$ depending only on $K,\phi,S$ such that whenever $m\ge M$ or $n\ge N$,
$$
 W_{m,n}>0\quad\Longleftrightarrow\quad
 U_{m,5}\ne\varnothing\ \text{ and }\ V_{n,5}\ne\varnothing.
$$
For given $\alpha$ one can compute the exact remaining answers in the finite rectangle $0\le m<M$, $1\le n<N$. The rectangle is a uniform upper bound, not a minimal exceptional set.

In particular $a_m\to c$ uniformly in the starting point as $m\to\infty$, and $b_n\to c$ as $n\to\infty$. Thus the leading coefficient when both indices tend to infinity is $1-1/d$.

### Relation to the earlier result

Ghioca, Nguyen and Tucker [1, Theorem 1.8] obtain existence outside a finite exceptional set under a truncated Vojta conjecture on $\mathbb P^1\times\mathbb P^1$. Their geometric inputs are the graph in Proposition 4.4 and a reduced inverse image in Proposition 4.16 of the revised manuscript. We use their separation of preperiod and period, with the graph of an arbitrary iterate and a one-dimensional estimate for fixed targets. Theorem A of [2] supplies the needed effective height inequality. Our additional claims are the weight asymptotic, a bounded-depth test in both directions and the treatment of infinity. The uniform primitive divisors in Goel [3, Theorem 1.2(2)] concern the first hit of a target under separate height hypotheses. That statement does not assert valuation one or exact preperiod and period simultaneously.

Nonemptiness in the first test at depth five is precisely membership in $A_1$ of [1, Definition 1.5]. Restricting $B_n$ to finite points in the second test gives their $A_2$. This follows from Lemma 2 below, also applied with that restriction. We use $x_m,x_{m+n}$ in the finite-endpoint condition throughout, as in their definition and Propositions 7.2 and 7.11. The condition displayed in Theorem 1.8 of arXiv v1 uses $x_n$ instead of $x_m$; that condition alone would not ensure that the affine difference is defined.

## 2. Why depth five suffices

**Lemma 2.** Let $u_j$ be the size of either family at depth $j\ge1$, with the indices $m$ or $n$ fixed. The limit $\rho=\lim_j u_j/d^j$ is rational and computable. For every $j\ge1$,
$$
 0\le u_j/d^j-\rho\le 4d^{-j}.
$$
The limit is positive exactly when $u_5>0$, and then
$$
 \rho\ge (d+d^2+d^3+d^4+d^5)^{-1}.
$$

*Proof.* Write $T_j$ for the set at level $j$. Its children are all the unramified preimages of members of $T_j$. Consequently
$$
 u_{j+1}=du_j-E_j,\qquad
 E_j=\sum_{\substack{\xi\text{ critical for }\phi\\\phi(\xi)\in T_j}}e_\phi(\xi).
$$
The sets $U_{m,j}$ at distinct depths are disjoint because $x_m$ is wandering. A point in $V_{n,j}$ enters its cycle for the first time at step $j$: the excluded predecessor is the only periodic preimage of the terminal point. Thus those levels are disjoint as well. Each critical point contributes to at most one $E_j$. Riemann-Hurwitz gives
$$
 \sum_{j\ge1}E_j\le
 2\sum_{\xi\ {\rm critical}}(e_\phi(\xi)-1)=4d-4 .
$$
Only finitely many losses are nonzero. Iterating the recursion gives
$$
 u_j=d^j\rho+\sum_{i\ge j}d^{j-i-1}E_i ,
$$
which proves the tail estimate. If $u_5>0$ then $u_1,\ldots,u_5$ are positive. Summing the last identity for these five indices and using $\sum_{j=1}^{i}d^{j-i-1}\le1/(d-1)$ gives
$$
 5\le(d+d^2+d^3+d^4+d^5)\rho+4.
$$
If $u_5=0$ all further levels are empty. Arbitrarily deep nonempty levels give an infinite path by finite branching. This also proves the promised equivalence with the unramified backward-orbit conditions.

To compute the finitely many losses, iterate each critical point over its number field. For $U_{m,j}$ only a hit on the wandering target $x_m$ matters. Stop at a hit, a repeated point, or when the canonical height is certified greater than that of $x_m$; thereafter the height cannot decrease. For $V_{n,j}$ only first entry into one of the specified cycles matters. Stop upon a repetition or certified positive canonical height. A repeated orbit has a finite list of points and a computable first entry time. Check all candidate depths directly, including the simple-branch conditions. The height tests terminate by the effective comparisons given next. $\square$

### Height conventions and effective lower bounds

Write $h$ for the absolute logarithmic projective height. From a coprime homogeneous lift of $\phi$ one computes a bound $C$ on $|h(\phi(z))-d h(z)|$ for every algebraic $z$. The upper bound follows by evaluation. For the lower one use homogeneous identities expressing a power of each coordinate in the ideal generated by the two forms, obtainable by linear algebra, and bound the coefficients at each place. Only finitely many finite places contribute coefficient errors. Telescoping gives
$$
 |\widehat h_\phi(z)-h(z)|\le B=C/(d-1),\qquad
 |\widehat h_\phi(z)-d^{-r}h(\phi^r(z))|\le B d^{-r}.
$$
We may increase $B$ to a positive integer. These are effective intervals since algebraic heights can be approximated with certified error. A point has height zero for $\widehat h_\phi$ exactly when it is preperiodic: the converse to the immediate implication follows from Northcott finiteness in its number field. Hence testing for repetition while refining the height intervals decides preperiodicity. All comparisons used as stopping conditions in Lemma 2 are strict, tested in parallel with iteration, not tests for equality of real heights.

In particular we can compute $\tau>0$ such that $H\ge\tau$ for every wandering $\alpha\in\mathbb P^1(K)$. Outside $h(\alpha)\le B+1$ use the lower bound $1$. Inside, enumerate a finite superset using the degree bound $[K:\mathbb Q]$ and the elementary coefficient bound $2^r\exp(r(B+1))$ for primitive minimal polynomials of degree $r$; include infinity. Decide preperiodicity and take positive rational lower bounds on the remaining canonical heights. Their minimum together with $1$ suffices.

## 3. Two effective contact estimates

For $s,t\in\mathbb P^1(K)$ distinct, let $i_p(s,t)$ be the valuation of their determinant in locally primitive integral coordinates. It is positive exactly when their reductions coincide. The product formula gives
$$
 \sum_{p\ \mathrm{finite}} i_p(s,t)w_p\le h(s)+h(t)+\log2. \tag{1}
$$
In contrast, for finite $s,t$,
$$
 v_p(s-t)=i_p(s,t)-\max(0,-v_p(s))-\max(0,-v_p(t)),
$$
with the negative part at zero taken as zero. In particular the two multiplicities agree when the common reduction is finite. Primes where a fixed finite $t$ reduces to infinity have total weight at most $h(t)$.

We use the following instance of Theorem A of [2]. For a smooth projective integral variety $X/K$, a reduced divisor $D$ with geometric normal crossings, a big line bundle $A$, specified projective heights and a fixed model away from a finite set, the theorem computes a proper closed subset $Z\supseteq D$ and a constant such that
$$
 \sum_{p\notin S_0:\ \bar z\in\bar D} w_p
 \ge h_{K_X+D}(z)-h_A(z)-C
 \quad(z\in X(K)\setminus Z).
 \tag{2}
$$
Here the degree bound and the error parameter are both one. The fixed normalized logarithmic discriminant of $K$ is absorbed into $C$. All applications here are over $K$, without changing the field of the points. Over $\overline K$ the graph used below is smooth and the reduced divisors on the line are disjoint unions of points, so both have geometric simple normal crossings. We take the standard projective models away from $S$. For a graph we may additionally omit primes dividing the denominators or resultant of the chosen homogeneous lift of the iterate. For a divisor on the line, clear the denominators of its binary form and omit primes where all coefficients vanish or the discriminant vanishes, so the reduced points remain distinct geometrically. These exclusions are computable for each fixed divisor. Every additional omission in a truncated or multiplicity-one sum costs at most the sum of the omitted weights. The heights of $\mathcal O(a,b)$ are $a h(s)+b h(t)$: monomial sections give them exactly for nonnegative degrees, and one takes differences for negative degrees. The same convention applies on the line.

**Lemma 3.** Let $D$ be a fixed reduced effective divisor of degree $r$ on $\mathbb P^1_K$ and $T$ a fixed finite set of places. For $z\in\mathbb P^1(K)$ off $D$, let $L_D(z)$ sum $w_p$ at the finite places outside $T$ where $z$ has intersection multiplicity exactly one with $D$. With computable constants,
$$
 (r-6)h(z)-O(1)\le L_D(z)\le r h(z)+O(1).
$$

*Proof.* Use a degree-$r$ binary form for $D$, scaled to be primitive locally, and evaluate on locally primitive coordinates. The valuation is the intersection multiplicity. The sum with these full multiplicities is at most $r h(z)+h(F)+\log(r+1)$ by the product formula, where $F$ denotes the coefficient vector. For the truncated sum, (2) with $A=\mathcal O(1)$ gives at least $(r-3)h(z)-O(1)$. The exceptional set on the line is finite and computable; one can absorb its points off $D$ by increasing the constant using a root height bound. Twice the truncated sum minus the full sum is at most the sum at multiplicity one. This proves both bounds, also trivially valid for $D=0$. $\square$

For $r\ge0$ and $n\ge1$ put
$$
 R_{r,n}=\sum_{\substack{p\notin S\\\bar x_{r+n}=\bar x_r}}w_p,\qquad
 J_{r,n}=\sum_{p\notin S} i_p(x_{r+n},x_r)w_p,\qquad
 D_{r,n}=d^{r+n}H.
$$
These are projective contacts, defined even if an orbit point is infinite.

**Lemma 4.** Fix $\ell\ge5$. There is a computable finite set $E_\ell\subseteq\mathbb P^1(\overline K)$ such that, uniformly for $r\ge0$, all wandering starting points and all sufficiently large $n$, if $x_r\notin E_\ell$, then
$$
 (1-3d^{-\ell})D_{r,n}-2d^rH-O_\ell(1)
 \le R_{r,n}\le J_{r,n}\le D_{r,n}+d^rH+O(1). \tag{3}
$$
Here and below constants may depend on $K,\phi,S$. All thresholds and error bounds are effective.

*Proof.* The upper estimate is (1). In (2) take $X=\mathbb P^1\times\mathbb P^1$, $A=\mathcal O(1,1)$ and the graph of $\phi^\ell$. It is smooth of bidegree $(d^\ell,1)$. At good places of the model its contacts at $(s,t)$ are exactly $\overline{\phi^\ell(s)}=\bar t$. Thus the lower estimate from (2) is
$$
 (d^\ell-3)h(s)-2h(t)-O_\ell(1)
$$
outside a computable proper closed subset. Choose a nonzero bihomogeneous form vanishing on that subset. Regard it as a binary form in $s$ with coefficients homogeneous of degree $b$ in $t$. Let $E_\ell$ contain the finitely many $t$ where all coefficients vanish, and include infinity. For other $t$, a zero in $s$ satisfies $h(s)\le b h(t)+C_\ell$ by evaluation and the one-variable root height bound. If the form is constant in $s$, no zero is possible for these $t$.

At $(s,t)=(x_{r+n-\ell},x_r)$ we have $\widehat h_\phi(s)=d^{n-\ell}\widehat h_\phi(t)$ and $\widehat h_\phi(t)\ge\tau$. For $n\ge\ell$ sufficiently large that $(d^{n-\ell}-b)\tau>(b+1)B+C_\ell$, the preceding bound is impossible. Substituting the height comparisons proves (3). $\square$

## 4. Long periods, uniformly in the preperiod

**Proposition 5.** For each $\ell\ge5$ and all sufficiently large $n$, uniformly in $m\ge0$ and the wandering starting point, at finite endpoints we have
$$
 \left|\frac{W_{m,n}}{D_{m,n}}-a_m\right|
 \le16d^{-\ell}+C_\ell d^{-n/2}. \tag{4}
$$
In addition, if $U_{m,5}$ is empty, then $W_{m,n}=0$ for every sufficiently large $n$, with a uniform threshold.

*Proof.* First, the primes for which $\bar x_m$ is periodic of period properly dividing $n$ have total weight at most
$$
 \sum_{1\le j\le n/2}J_{m,j}
 \le C\,d^{m+n/2}H. \tag{5}
$$
Indeed (1) bounds a summand by $d^{m+j}H+d^mH+O(1)$, and the geometric sum absorbs the other terms since $H\ge\tau$.

Enlarge the exceptional target set to
$$
 F_\ell=E_\ell\cup\phi(E_\ell)\cup
 \bigcup_{j=1}^{\ell}\phi^j(\operatorname{Crit}(\phi)).
$$
If $x_m\notin F_\ell$, every depth-$\ell$ inverse image is simple; for $m>0$ one whole branch of size $d^{\ell-1}$ is excluded. Thus
$$
 |U_{m,\ell}|/d^\ell=c_m,\qquad
 c_0=1,\quad c_m=c\ \ (m>0).
$$
Lemma 2 gives $|a_m-c_m|\le4d^{-\ell}$.

For $m>0$ the contact set counted by $R_{m-1,n}$ is contained in that for $R_{m,n}$, by good reduction. The difference counts exactly preperiod $m$ and period dividing $n$: if $\bar x_m$ is periodic of period dividing $n$, then a periodic predecessor has the same period and hence is detected by $R_{m-1,n}$. For $m=0$ put $R_{-1,n}=0$. Set $P=R_{m,n}-R_{m-1,n}$. Discard contacts with a proper period by (5), those with projective multiplicity at least two by $J_{m,n}-R_{m,n}$, and those with $\bar x_m=\infty$ by $h(x_m)$. At the remaining primes the affine valuation is one, so
$$
 0\le P-W_{m,n}
 \le C\,d^{m+n/2}H+(J_{m,n}-R_{m,n})+h(x_m).
 \tag{6}
$$
Although some discarded contacts at infinity may themselves qualify, this only weakens the estimate.

Put $D=D_{m,n}$. By (3) at $m$ and, if applicable, $m-1$, whose target is outside $E_\ell$,
$$
 |P-c_mD|\le 6d^{-\ell}D+O_\ell(d^mH+1),\qquad
 J_{m,n}-R_{m,n}\le3d^{-\ell}D+O_\ell(d^mH+1).
$$
Together with the estimate for $a_m$ this gives (4).

### The finite target list

Suppose now $y=x_m\in F_\ell$ is finite. For $m>0$ also record $v=x_{m-1}\in\phi^{-1}(y)$, allowing $v=\infty$; for $m=0$ there is no exclusion. These data range over a computable finite list, independently of $m$ and $\alpha$. Form the reduced divisor $D_U$ of the points in $U_{m,\ell}$. It is defined over $K$ since the data are $K$-rational.

Let $z=x_{m+n-\ell}$ for $n\ge\ell$. Then $\phi^\ell(z)-y=x_{m+n}-x_m\ne0$ is finite. Outside a fixed finite set of primes, valuation one of this difference together with the predecessor exclusion is equivalent to simple contact of $z$ with $D_U$. Here are the local details, to be used again below.

Pass to a splitting field of the zeros and poles of the rational function $\phi^\ell(z)-y$. Exclude the ramified primes, the bad-reduction primes, the primes where $y$ is not integral, and primes where distinct zeros or poles coincide after reduction. Also exclude collisions of distinct points among the images under $\phi^{\ell-1}$ of the zeros and the forbidden predecessor, when present. For the numerator and denominator factored into homogeneous linear forms of equal total degree, exclude primes where the scalar ratio is not a unit or the chosen coordinates of any factor are not integral and primitive. These are finite computable exclusions, projected down to $K$. Indeed one may clear denominators and take the prime divisors of finitely many nonzero coefficients, scalars and determinants of distinct points.

At any remaining prime and any extension above it, locally primitive coordinates for $z$ can meet at most one zero or pole. Positive valuation requires a zero. The valuation there is its multiplicity times the positive valuation of its linear factor, since every other factor is a unit. The extension is unramified, so the valuation is unchanged on $K$. Valuation one therefore requires a simple zero and contact of order one, including in the chart at infinity. For $m>0$, the predecessor exclusion is exactly $\bar x_{m+n-1}\ne\bar v$, since $\phi^{\ell-1}(z)=x_{m+n-1}$. By the excluded collisions it holds precisely for the allowed branches. One may also exclude the finitely many scaling primes of the binary form for $D_U$ so that its local multiplicity is measured by the same linear factors.

Thus the discrepancy from the simple-contact weight of $D_U$ is bounded by a fixed total weight of excluded primes and (5). If $u=|U_{m,\ell}|$, Lemma 3 gives
$$
 \left|W_{m,n}-u h(z)\right|
 \le 6h(z)+O_\ell(1)+C\,d^{m+n/2}H .
$$
Since $u\le d^\ell$ and $h(z)=d^{-\ell}D+O(1)$, Lemma 2 proves (4) in this case as well.

Finally, $U_{m,5}=\varnothing$ requires $x_m\in F_5$ since the other targets have all the unramified branches counted above. Apply the finite-list argument with $\ell=5$. No prime outside the excluded set can work when $n\ge5$. At each excluded prime of good reduction a portrait satisfies $m+n\le q_p+1$, the cardinality of the projective line over the residue field. This gives the exact assertion of nonexistence uniformly for large $n$. $\square$

## 5. Fixed period and the contribution at infinity

For a finite point $\beta$ of exact period $n$, membership in $B_n$ means that the multiplier $(\phi^n)'(\beta)$ differs from $1$. Suppose infinity has exact period $n$. Write $g(t)=1/\phi^n(1/t)$, regular at zero and vanishing there, and let $e$ and $k$ be the vanishing orders of $g$ and $g(t)-t$ at zero. Then
$$
 G_n(1/t)=\frac{t-g(t)}{t g(t)},\qquad
 \operatorname{ord}_\infty G_n=k-1-e.
$$
If $e>1$ then $k=1$; if $k>1$ then $e=1$. Hence the affine rational function has a simple zero at infinity exactly when $k=3$. The order $k$ is the projective fixed-point multiplicity, not the order of the affine difference.

**Proposition 6.** For fixed $n\ge1$, each $\ell\ge5$ and all $m\ge\ell$ with finite endpoints,
$$
 \left|\frac{W_{m,n}}{D_{m,n}}-b_n\right|
 \le 10d^{-n-\ell}+C_{n,\ell}d^{-m}. \tag{7}
$$
If $V_{n,5}$ is empty, then $W_{m,n}=0$ for every sufficiently large $m$ with that period. The constants and thresholds are uniform in the starting point.

*Proof.* Use the rational function
$$
 F_{n,\ell}(z)=G_n(\phi^\ell(z))=\phi^{n+\ell}(z)-\phi^\ell(z).
$$
The right-hand side denotes a rational function after cancellation. At $z=x_{m-\ell}$ it is the actual finite, nonzero difference. A zero above $\beta=\phi^\ell(z)$ has order $e_{\phi^\ell}(z)\operatorname{ord}_{\beta}G_n$. Thus the simple zeros are precisely the unramified preimages of simple zeros of $G_n$. Every zero of $G_n$ is fixed by $\phi^n$, possibly at infinity. From the simple zeros of $F_{n,\ell}$ retain only those above points of exact period $n$ and with $\phi^{\ell-1}(z)\ne\phi^{n-1}(\beta)$. Their reduced divisor $D_V$ is exactly the divisor of $V_{n,\ell}$ and is defined over $K$.

Use the same local factorization and finite exclusions as in Proposition 5 for this fixed rational function. Include all cycle points of the images of the zeros and all images of those zeros under $\phi^{\ell-1}$ in the finite list of projective points whose distinct reductions must be preserved. These exclusions depend on $K,\phi,n,\ell$, not on $\alpha$ or $m$. At the remaining primes, valuation one is equivalent to meeting a simple zero with multiplicity one. The period of its terminal point is unchanged upon reduction. Its reduced predecessor is on the cycle if and only if it equals the unique cyclic predecessor. Since $m\ge\ell\ge1$, excluding that predecessor is exactly the requirement that the first periodic point occur at step $m$. This reasoning works without removing the primes where the terminal point reduces to infinity: the canceled rational function already accounts for both denominators. Both iterates at the input are finite over $K$, so evaluating that function is legitimate.

With $r=|V_{n,\ell}|$, Lemma 3 now gives
$$
 |W_{m,n}-r h(x_{m-\ell})|\le 6h(x_{m-\ell})+O_{n,\ell}(1).
$$
Use $h(x_{m-\ell})=d^{-n-\ell}D_{m,n}+O(1)$, $r\le(d^n+1)d^\ell$ and Lemma 2 to obtain (7). If $V_{n,5}=\varnothing$, take $\ell=5$. Only the finitely many excluded primes can then occur, and again $m+n\le q_p+1$ at every such good prime. $\square$

## 6. Uniformity and the exceptional rectangle

*Proof of Theorem 1.* For any fixed $\ell\ge5$, the set $F_\ell$ in Proposition 5 has bounded computable height. Since $\widehat h_\phi(x_m)\ge d^m\tau$, all sufficiently large $m$ avoid it, uniformly in $\alpha$. Thus $|a_m-c|\le4d^{-\ell}$ for these $m$. Also $x_j=\infty$ is impossible once $d^j\tau>\widehat h_\phi(\infty)$. These comparisons use computable upper bounds, not equality decisions.

By (4), for every rational $\delta>0$ we can choose $\ell$, then $N_\delta$, so that
$$
 |W_{m,n}/D_{m,n}-a_m|\le\delta
$$
for every $n\ge N_\delta$ and every $m$ at finite endpoints. For each such $n$, fix a wandering starting point and let $m\to\infty$. Such points exist by taking $h(\alpha)>B+1$. Equation (7), first with fixed $\ell$ and then with $\ell$ arbitrarily large, implies $|b_n-c|\le\delta$. The same $N_\delta$ works for every such $n$, without requiring the constants in (7) to be uniform in $n$.

For $n\ge N_\delta$, the product formula in Theorem 1 now has error at most $\delta(1+1/c)$ since $0\le a_m\le1$. For the finitely many $n<N_\delta$, (7) and $a_m\to c$ give the formula uniformly and effectively as $m\to\infty$. This proves the asserted two-index limit.

For the exact existence test put $\eta=(d+d^2+d^3+d^4+d^5)^{-1}$. Increase $N$ until the errors in the long-period comparison with $a_m$ are below $\eta/2$, $b_n>c/2$ for $n\ge N$, and the zero case of Proposition 5 applies. For $n\ge N$ all $V_{n,5}$ are nonempty. When $U_{m,5}$ is nonempty we have $a_m\ge\eta$, so $W_{m,n}>0$; otherwise Proposition 5 rules it out. For $1\le n<N$ take $M$ large enough that $a_m>c/2$ for $m\ge M$ and the estimates relative to $b_n$ in (7) have errors below $\eta d^{-n}/2$. Also impose all the zero-case thresholds of Proposition 6. This is a finite maximum. The positive cases follow since $b_n\ge \eta d^{-n}$ when $V_{n,5}\ne\varnothing$. The zero cases follow from Proposition 6, not merely from a zero limiting coefficient.

For a fixed $\alpha$ factor the principal fractional ideal of $x_{m+n}-x_m$ for every pair in the rectangle with finite endpoints. Test the primes outside $S$ of valuation one by iterating in their finite residue fields. This computes the exact exceptions to the two tests. If only the original conditions of [1] are wanted, restrict to finite $\beta$ in the second test and apply this same finite verification to its admissible pairs. The computable rectangle is uniform; it is not claimed to be the minimal exceptional set valid for all $\alpha$ at once. No numerical value of the uniform bound is asserted. $\square$

### An additional family

Let $\phi(z)=z+1/z$. At $n=1$ there is no finite fixed point. But $G_1(z)=1/z$ has a simple zero at infinity. The off-cycle preimage of infinity is $0$, a simple pole of $\phi$. The critical points $1,-1$ have real orbits increasing in absolute value, so neither reaches $0$. Consequently $|V_{1,j}|=2^{j-1}$ and $b_1=1/4$. For every wandering starting point, as $m\to\infty$,
$$
 W_{m,1}\sim 2^{m-1}\widehat h_\phi(\alpha).
$$
The two orbit points are finite for large $m$, even though their common reduction at a contributing prime is infinity. In this example the original finite-point test excludes period one.

## AI Usage

OpenAI Dot developed and checked the argument and drafted this note for OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

1. D. Ghioca, K. D. Nguyen and T. J. Tucker, [Squarefree doubly primitive divisors in dynamical sequences](https://doi.org/10.1017/S0305004117000500), Math. Proc. Cambridge Philos. Soc. **164** (3), May 2018, 551–572. Published online 27 June 2017. [Revised manuscript](https://personal.math.ubc.ca/~dghioca/papers/SquarefreeRev_21Dec.pdf); [arXiv v1](https://arxiv.org/html/1608.01361v1).
2. OpenAI, [Vojta's conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), preprint, 11 December 2026, [Theorem A and height conventions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271).
3. D. Goel, [The Uniform Dynamical S-Unit Conjecture Holds with Linear Bounds; Dynamical Lang Captures Minimal Resultants](https://hexagonmath.org/pdf/2612.01670v1), preprint, 13 December 2026, Theorem 1.2(2).
