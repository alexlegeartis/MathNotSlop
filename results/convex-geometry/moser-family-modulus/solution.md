# The Sharp Modulus Threshold for Moser Families

Alexey Kravatskiy · [OpenSmallProblems](https://opensmallproblems.github.io/) · 14 December 2026

## Abstract

A Moser family contains an isometric copy of every planar rectifiable curve of length one. Fässler and Orponen proved a uniform positive lower bound for its $p$-modulus when $p>3$ and asked about $2<p\le3$. We prove the bound for every $p>2$, which is sharp. The proof constructs a Lipschitz graph by choosing one random layer at a time. Conditional on earlier choices, the random contributions from disjoint cubes of each color are independent. The remaining layers smooth the graph measure, allowing a uniform estimate over isometries. We also obtain sharp thresholds for higher-dimensional graphs with prescribed regularity. The minimum area in Moser's worm problem remains undetermined.

## 1. The modulus question

For a family $\Gamma$ of $m$-dimensional sets in $\mathbb R^d$ and $1\le p<\infty$, write

$$
\operatorname{Mod}_p(\Gamma)=
 \inf_{\rho}\left\{\int_{\mathbb R^d}\rho^p\,dz:
 \int_S\rho\,d\mathcal H^m\ge1\ \text{for every } S\in\Gamma\right\},
$$

where $\rho:\mathbb R^d\to[0,\infty]$ is Borel and $\mathcal H^m$ agrees with Lebesgue measure on $m$-planes. The infimum is over densities defined pointwise, not up to null sets.

Moser asked how small an area can contain a copy of every planar curve of length one. Marstrand [1] proved a positive lower bound. Fässler and Orponen [2, pp. 2, 17 of the preprint] asked for the threshold for positive modulus. They established positivity for $p>3$ and observed the obstruction at $p\le2$. Their remark about $p>2$ for families containing copies of all $1$-Ahlfors regular sets concerns a stronger hypothesis than containing all Lipschitz graphs.

**Theorem 1.** Every planar Moser family satisfies $\operatorname{Mod}_p(\Gamma)\ge c_p>0$ for every $p>2$. For $1\le p\le2$ there exists a planar Moser family of zero $p$-modulus.

Only a graph version is needed. For $1\le m<d$ put $q=d-m$. For $1\le s\le2$, let $\mathcal G_s$ be the graphs of all $1$-Lipschitz maps $f:[0,1]^m\to[0,1]^q$; for $s>1$ require also that $f$ be continuously differentiable with $\|Df(x)-Df(y)\|\le |x-y|^{s-1}$. Define

$$
D=m+s q,\qquad p_*=\frac{D}{m}.
$$

**Theorem 2.** If $\Gamma$ contains an isometric copy of every member of $\mathcal G_s$, then $\operatorname{Mod}_p(\Gamma)\ge c_{d,m,s,p}>0$ for every $p>p_*$. There is such a family with zero modulus for all $1\le p\le p_*$.

For $s=1$ the threshold is $d/m$. In particular, when $m=1,d=2$, each graph contains a subarc of length one. A density admissible for a Moser family therefore has integral at least one on some isometric copy of each graph. Thus the lower bound in Theorem 2 implies that in Theorem 1.

## 2. A simultaneous intersection bound

Write $|E|$ for $d$-dimensional volume. Throughout the proof $C$ can change from line to line and depends only on $d,m,s$.

**Lemma 3.** Let $(E_i)$ be countably many open subsets of $\mathbb R^d$ with $\sum_i |E_i|\le1$. For every integer $K\ge0$ there is a single $G\in\mathcal G_s$ such that for all $i$, all isometries $T$, and all integers $k\ge K$,

$$
\mathcal H^m(G\cap T E_i)
 \le C\left(2^{s q k}(k-K+1)^{2q}|E_i|+(k+1)2^{-mk}\right). \tag{1}
$$

### The random graph and its conditional density

Take a nonnegative smooth function $\phi$ supported in $(-1,1)^m$ and at least one on $[-1/2,1/2]^m$. Let $\xi_{k,v}$ be independent random vectors in $\mathbb R^q$ with a common smooth density $\eta$ supported in the unit ball. Consider

$$
f(x)=\tfrac12\mathbf 1+
 \sum_{k\ge K} a_k \sum_{v\in\mathbb Z^m}
       \phi(2^k x-v)\xi_{k,v},
 \qquad a_k=\frac{c\,2^{-s k}}{(k-K+1)^2}. \tag{2}
$$

Here $\mathbf 1\in\mathbb R^q$ has all entries one. We only use $x\in[-1,2]^m$, so each layer uses finitely many coefficients. Fix all auxiliary smooth functions in terms of the dimensions. The summand at level $k$ and its first two derivatives have uniform bounds $C a_k 2^{j k}$ for derivative order $j=0,1,2$, by bounded overlap. Its derivative has $(s-1)$-Hölder seminorm at most $C a_k 2^{s k}$ for $s>1$, using the smaller of twice the first derivative bound and the second derivative bound times the distance. Choosing $c>0$ sufficiently small makes every realization a map into $[0,1]^q$ with graph in $\mathcal G_s$ on $[0,1]^m$.

Take a smooth cutoff $0\le\chi\le1$ supported in $(-1,2)^m$ and equal to one on $[0,1]^m$. Fix any coefficients of levels below $k$, and let $\mu_k$ be the average over the remaining levels of the pushforward of $\chi(x)\,dx$ by $x\mapsto(x,f(x))$. This definition applies to every fixed prefix of coefficients. Averaging $\mu_{k+1}$ over layer $k$ gives $\mu_k$.

The measure $\mu_k$ has a density $g_k$ on $\mathbb R^d$ satisfying

$$
\|g_k\|_\infty\le C a_k^{-q},\qquad
 \operatorname{Lip}(g_k)\le C a_k^{-q-1}. \tag{3}
$$

Indeed, for a given $x$ select the nearest grid vertex $v$ to $2^k x$ coordinatewise. In a neighborhood of $x$, keep this $v$ fixed and condition on all coefficients except $\xi_{k,v}$. Write the resulting function as $b(x')+r(x')\xi_{k,v}$, with $r(x')=a_k\phi(2^k x'-v)\ge a_k/2$ there. Both $b$ and $r$ have bounded first derivatives. The local density is the average of

$$
\chi(x')\,r(x')^{-q}\eta\left(\frac{y-b(x')}{r(x')}\right).
$$

Its magnitude and first derivatives give (3), since the argument of $\eta$ is bounded on the support of $\eta$ and its derivatives. These local formulas agree on overlaps by continuity. The bounds are uniform in the prefix and give the global estimate, including near the boundary of the cutoff.

### One step of the construction

Fix a Borel set $A$ and all layers before $k$. View $X=\mu_{k+1}(A)$ as a random variable in the coefficients of layer $k$ only, with mean $Y=\mu_k(A)$. Divide the base into cubes $2^{-k}(j+[0,1)^m)$, $j\in\mathbb Z^m$. The contribution to $X$ from each cube belongs to $[0,v_k]$ with $v_k=2^{-mk}$. It depends only on the layer-$k$ coefficients at that cube's vertices: every later coefficient has already been averaged out. Color the cubes by $j\bmod 2$ coordinatewise. Within each of the $2^m$ colors the contributions are independent because their vertex sets are disjoint.

We record a tail estimate for every $t>0$:

$$
\Pr\{\sqrt X>\sqrt Y+C\sqrt{t v_k}\}\le 2^m e^{-t}. \tag{4}
$$

For one color write $U$ for its sum and $V$ for its mean. For $0\le\lambda\le1$, convexity of the exponential on $[0,1]$ after division of each summand by $v_k$ gives

$$
\mathbb E\exp(\lambda(U-V)/v_k)
 \le \exp((e^\lambda-1-\lambda)V/v_k)
 \le \exp(\lambda^2 V/v_k).
$$

If $V=0$ the sum vanishes almost surely. Otherwise choose $\lambda=\min(1,\sqrt{t v_k/V})$ and apply Markov's inequality. Outside an event of probability at most $e^{-t}$, $U\le V+2\sqrt{t v_k V}+2t v_k$. Summing over colors and using Cauchy–Schwarz proves (4).

### All sets and all isometries

Cut each $E_i$ into its intersections with the open cubes $u+(-1,1)^d$ for $u\in\mathbb Z^d$, translating each piece back to $(-1,1)^d$. Denote the resulting list by $(B_j)$. These sets are open, and their volumes sum to at most $2^d$. Translations can be absorbed into the isometries.

For $T(z)=Rz+b$ we may restrict to orthogonal $R$ and $|b|\le C$: otherwise $T B_j$ misses the fixed support box of all $\mu_k$. Give these isometries the metric $\operatorname{dist}(T,T')=\|R-R'\|+|b-b'|$. For every prefix,

$$
\begin{aligned}
 |\mu_k(T B_j)-\mu_k(T' B_j)|
 &\le\int_{B_j}|g_k(T z)-g_k(T' z)|\,dz\\
 &\le C |B_j|a_k^{-q-1}\operatorname{dist}(T,T').
\end{aligned}
$$

Thus we need no regularity of the boundary of $B_j$.

Choose a large constant $L$ depending only on $d,m,s$. If $|B_j|\le 2^{-L(k+1)}$, then (3) gives $\mu_{k+1}(T B_j)\le C v_k$ for every choice of layer $k$. This follows from $a_{k+1}^{-1}\le C 2^{s(k+1)}(k+2)^2$. At each step we test this volume condition anew. There are at most $2^d 2^{L(k+1)}$ other pieces. Increasing $L$ if needed, the preceding continuity bound at both levels $k$ and $k+1$ shows that replacing $T$ by a point of a $2^{-L(k+1)}$-net costs at most $C v_k$ in either mass. The net has at most $2^{C(k+1)}$ points by covering the bounded set of matrix entries and translations by cubes.

Apply (4) to every remaining piece at every net point with $t=C_0(k+1)$, choosing $C_0$ so large that the sum of the failure probabilities is less than one. Hence one can fix layer $k$ so that, for all $j,T$,

$$
\sqrt{\mu_{k+1}(T B_j)}
 \le \sqrt{\mu_k(T B_j)}+C\sqrt{(k+1)2^{-mk}}. \tag{5}
$$

Here we used $|\sqrt{a}-\sqrt{b}|\le\sqrt{|a-b|}$ to leave the net, and included the small pieces by the deterministic bound above.

### Passage to the graph

Choose successive layers starting at $K$ by (5). The resulting function $f$ has graph $G$ on $[0,1]^m$. For $\ell>k\ge K$, summing (5) and using (3) at level $k$ gives

$$
\sqrt{\mu_\ell(T B_j)}
 \le C a_k^{-q/2}|B_j|^{1/2}
    + C\sqrt{(k+1)2^{-mk}}.
$$

All completions of a prefix of length $\ell-K$ differ from $f$ by at most $C\sum_{r\ge\ell}a_r\to0$ uniformly. Thus $\mu_\ell$ converges weakly to the pushforward $\mu$ of $\chi(x)\,dx$ on this extended graph. Since $T B_j$ is open, $\mu(T B_j)\le\liminf_\ell\mu_\ell(T B_j)$. The map $x\mapsto(x,f(x))$ is $\sqrt2$-Lipschitz, so $\mathcal H^m(G\cap T B_j)\le 2^{m/2}\mu(T B_j)$.

Finally, for any fixed $T$ only a bounded number of the original cubes meet $T^{-1}G$, since its diameter is bounded. Summing the squared estimate over those pieces of $E_i$ gives (1). This completes the proof of Lemma 3.

∎

## 3. The threshold and sharpness

### Positive modulus

Fix $p>D/m$ and choose $1/p<\sigma<m/D$. In Lemma 3 take $K=0$ and, for each nonempty $E_i$, take $k=\lfloor D^{-1}\log_2(1/|E_i|)\rfloor$. Then

$$
\sup_T\mathcal H^m(T G\cap E_i)
 \le C |E_i|^{m/D}\log^{2q}(e/|E_i|)
 \le C_\sigma |E_i|^\sigma . \tag{6}
$$

The same graph works for every $i$ since (1) holds for all $k$, and inverses of isometries are isometries.

Let $\tau=2^{-1-m/2}$ and suppose that a nonnegative Borel density $\rho$ satisfies $\int \rho^p<\varepsilon$. By outer regularity take open sets

$$
E_i\supset\{\rho>\tau 2^i\},\qquad
 |E_i|\le 2\varepsilon \tau^{-p}2^{-pi}, \qquad i=0,1,\ldots .
$$

Their volumes sum to at most one for small $\varepsilon$. The pointwise inequality $\rho\le\tau+\sum_{i\ge0}\tau 2^{i+1}\mathbf 1_{E_i}$ holds also where $\rho=\infty$. By monotone convergence and (6), for every isometry $T$,

$$
\int_{T G}\rho\,d\mathcal H^m
 \le\tfrac12+C_{d,m,s,\sigma,p}\varepsilon^\sigma
                 \sum_{i\ge0}2^{(1-p\sigma)i}<1
$$

when $\varepsilon$ is sufficiently small. We used $\mathcal H^m(G)\le 2^{m/2}$. Hence $\rho$ cannot be admissible, proving the positive assertion of Theorem 2.

### Zero modulus at and below the threshold

Place every graph with the point above the center of its base at the origin. For $s>1$ also rotate its tangent plane there to $P=\mathbb R^m\times\{0\}$. For $s=1$ use the same $P$ without requiring tangency. At a base displacement $h$ from the center, the resulting point $z$ satisfies

$$
|h|\le |z|\le\sqrt2 |h|,\qquad
 \operatorname{dist}(z,P)\le |z|^s .
$$

The second inequality is trivial for $s=1$; for $s>1$ it follows by integrating the derivative difference along the segment of length $|h|$. Define

$$
w(z)=\frac{1}{|z|^m\log(e/|z|)}
 \quad\text{if }0<|z|<1/4\ \text{and } \operatorname{dist}(z,P)\le |z|^s,
$$

and set $w=0$ elsewhere. Its support in a ball of radius $r$ about zero has volume at most $C r^{m+s q}$. Dyadic shells give $\int w^p\le C_p\sum_{j\ge2}2^{(mp-D)j}j^{-p}<\infty$ for $1\le p\le D/m$, since $D/m>1$. On each placed graph, projection back to the original base is $1$-Lipschitz. Thus the integral of $w$ there dominates a positive constant times

$$
\int_{|h|<1/8}\frac{dh}{|h|^m\log(e/|h|)}=\infty.
$$

All positive multiples of $w$ are admissible, giving zero modulus and completing Theorem 2.

For a planar Moser family of zero modulus, place every unit curve through the origin and take $m=s=1$, $d=2$ above. The distance to the origin is $1$-Lipschitz and its image on each curve contains a nontrivial interval $[0,r]$. Consequently the integral of the radial $w$ on each curve is infinite. This completes Theorem 1.

## 4. Area occupied by parts of unit curves

Fässler and Orponen [2, Cor. 1.2] also considered what happens when one keeps only a portion of each curve.

**Corollary 4.** Fix $0<\delta\le1$. Suppose $A\subset\mathbb R^2$ meets some isometric copy of every simple rectifiable arc of length one in a set of length at least $\delta$. Then its Lebesgue outer measure satisfies

$$
|A|^*\ge c\,\frac{\delta^2}{\log(e/\delta)}
$$

for an absolute constant $c>0$.

*Proof.* Take any open $E\supset A$ with area $a\le1$; it suffices to bound such $a$ from below. Put $L=\log(e/a)$ and choose $K=k=\lfloor \tfrac12\log_2(L/a)\rfloor$ in (1) with $m=s=1$, $d=2$. The graph contains a subarc of length one. Applying the hypothesis to that arc gives

$$
\delta\le C(2^k a+(k+1)2^{-k})\le C\sqrt{a\log(e/a)}.
$$

If $a<c\delta^2/\log(e/\delta)$, monotonicity of $a\log(e/a)$ on $(0,1]$ would give $\delta^2\le C^2 c(3+\log(1/c))\delta^2$, impossible for sufficiently small $c$. Taking the infimum over $E$ proves the claim. ∎

A disk of radius $\delta$ about the initial point contains the first $\delta$ units of any simple arc. The corollary is within a logarithm of that area scale for simple arcs.

## AI Usage

OpenAI Dot developed the argument and drafted this note as part of OpenSmallProblems.

## References

1. J. M. Marstrand. [Packing smooth curves in $R^q$](https://doi.org/10.1112/S0025579300009542). Mathematika 26 (1979), 1–12.

2. K. Fässler and T. Orponen. [Curve packing and modulus estimates](https://doi.org/10.1090/tran/7175). Trans. Amer. Math. Soc. 370 (2018), 4909–4926. [Preprint, v2](https://arxiv.org/pdf/1602.01707v2#page=2).
