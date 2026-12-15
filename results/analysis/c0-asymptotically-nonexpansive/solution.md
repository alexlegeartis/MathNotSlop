# The Weak Fixed Point Property of $c_0$ for Asymptotically Nonexpansive Maps

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

Every asymptotically nonexpansive selfmap of a nonempty weakly compact convex subset of $c_0$ has a fixed point. This answers a question of Japón Pineda. The proof compares two long pieces of one orbit with the same weak limit in each time coordinate. The orbit of a midpoint follows this sequence to within half the original radius plus an arbitrarily small error. Returns with bounded gaps then give an orbit of at most half the original radius.

## 1. The question

Write $c_0$ for the real sequences converging to zero, with the supremum norm. Let $C\subset c_0$ be nonempty, weakly compact and convex. Maurey [1, Section 7] proved that every nonexpansive selfmap of $C$ has a fixed point. Japón Pineda [2, p. 184 and Remark 3.2] asked whether the same holds if $T:C\to C$ satisfies

$$
\|T^n x-T^n y\|\le k_n\|x-y\|\qquad(x,y\in C,\ n\ge1),
 \qquad k_n\longrightarrow1. \tag{1}
$$

We prove a slightly stronger assertion. The uniform additive error below is the one used in the intermediate sense of asymptotic nonexpansiveness [3, Eq. (2.1)].

**Theorem 1.** Suppose $T:C\to C$ satisfies

$$
e_n=\sup_{x,y\in C}\big(\|T^nx-T^ny\|-\|x-y\|\big)\longrightarrow0. \tag{2}
$$

There exists $a\in C$ such that $T^na\to a$ in norm. If some positive power of $T$ is norm continuous, then $Ta=a$. In particular, every map satisfying (1) has a fixed point.

Indeed (1) makes $T$ Lipschitz and gives $0\le e_n\le\max(k_n-1,0)\operatorname{diam} C$. We assume (2) throughout the proof.

## 2. The radius of an orbit

Let $\omega(x)$ be the set of weak subsequential limits of $(T^nx)$. The weak topology on $C$ is compact and metrizable: on a bounded subset of $c_0$, coordinatewise convergence induces the weak topology since $c_0^*=\ell_1$. Choose a minimal nonempty closed convex $K\subseteq C$ such that

$$
x\in K\quad\Longrightarrow\quad\omega(x)\subseteq K. \tag{3}
$$

This follows by Zorn's lemma since $C$ is eligible and any nested family has nonempty intersection by weak compactness. We do not require $T(K)\subseteq K$.

For $a\in K$ define the asymptotic radius about $y$ and the size of the coordinate tails by

$$
r_a(y)=\limsup_{n\to\infty}\|T^n a-y\|\quad(y\in c_0),
 \qquad E_a=\lim_{b\to\infty}\limsup_{n\to\infty}
                         \sup_{i>b}|(T^na)_i|.
$$

**Lemma 2.** For every $a\in K$, $r_a$ is constant on $K$, with value $E_a$.

*Proof.* The function $r_a$ is convex and $1$-Lipschitz, hence weakly lower semicontinuous. For $y\in K$ and $m\ge1$,

$$
r_a(T^my)=\limsup_{n\to\infty}\|T^m(T^na)-T^my\|
      \le r_a(y)+e_m.
$$

Thus $r_a(w)\le r_a(y)$ for every $w\in\omega(y)$. The set of minimizers on $K$ is nonempty, closed, convex and satisfies (3), so $r_a$ is constant on $K$, say $R$.

Every $y\in c_0$ has $r_a(y)\ge E_a$ by its vanishing coordinate tail. Suppose $R>E_a$. Choose $y_0\in K$ and $b\ge1$ with

$$
\limsup_{n\to\infty}\sup_{i>b}|(T^na-y_0)_i|<R.
$$

For each $1\le i\le b$ choose two points of $\omega(a)$ attaining the lower and upper limits of $(T^na)_i$ in coordinate $i$. This is possible by weak compactness. Each chosen point is in $K$ and has distance at most $R$ from every point of $K$, by weak lower semicontinuity of the norm. Let $v$ be the average of the $2b$ chosen points. In each of the first $b$ coordinates the two extremes differ by at most $R$, and all the other entries of the average lie between them. Hence $\limsup_n |(T^n a-v)_i|\le (1-1/(2b))R$ there. For small $t>0$, the point $(1-t)y_0+tv$ still satisfies the strict tail bound and now has radius strictly below $R$ in all first $b$ coordinates. This contradicts constancy on $K$. ∎

## 3. Reducing the radius

**Lemma 3.** For every $a\in K$ there is $z\in K$ with $E_z\le E_a/2$.

*Proof.* Set $R=E_a$. In $C^{\mathbb Z}$, equipped with the product of the weak topologies, consider the limit points of translates of the orbit of $a$. These are the sequences $u=(u_i)_{i\in\mathbb Z}$ for which some $s_\ell\to\infty$ satisfies

$$
T^{s_\ell+i}a\rightharpoonup u_i\qquad (i\in\mathbb Z). \tag{4}
$$

Negative exponents in the finitely many initial terms for each $i$ can be filled with $a$. This is a nonempty compact set, being the intersection of the closures of the tails of the translates. It lies in $K^{\mathbb Z}$ by (3) and is invariant under the shift $S(u)_i=u_{i+1}$ and its inverse.

Choose a minimal nonempty compact shift-invariant subset $M$ with $S(M)=M$ by nested intersections. The map $u\mapsto u_0$ from $M$ to $c_0$ in norm is a pointwise limit of its continuous finite coordinate truncations. By the Baire category theorem it has a point of continuity $u$; put $z=u_0$. Fix a sequence as in (4) for this $u$.

Given $\epsilon>0$, choose $N\ge1$ such that $e_n\le\epsilon$ for $n\ge N$. There is an open neighborhood $V$ of $u$ in $M$ such that $\|v_0-z\|<\epsilon$ for $v\in V$. The set

$$
J=\{j\ge N:S^{-j}u\in V\}
$$

meets every sufficiently late interval of some fixed integer length $H$. Indeed all two-sided orbits are dense in $M$, so finitely many $S^k V$ with $|k|\le B$ cover $M$. Apply this cover to $S^{-(m+B)}u$ to find $j\in J\cap[m,m+2B]$ for $m\ge N$. We may take $H=2B$. In particular $\|u_{-j}-z\|<\epsilon$ on $J$.

We adapt Maurey's two-point argument [1, Section 7] to finite windows. Fix $L\ge N$. Choose two members $s<t$ of $(s_\ell)$ and set $p=T^{s-2L}a$, $q=T^{t-2L}a$, with $s>2L$, so that

$$
\begin{aligned}
 \|p-q\|&\le R+2\epsilon,\\
 \min\{|(T^{s-j}a-u_{-j})_i|,|(T^{t-j}a-u_{-j})_i|\}
     &\le\epsilon\qquad(0\le j\le L,\ i\ge1).
\end{aligned}
$$

To see this, first take $s$ large enough that $\|p-u_{-2L}\|\le R+\epsilon$ by Lemma 2. Pick a coordinate cutoff $b$ beyond which the finitely many vectors $T^{s-j}a-u_{-j}$ for $j=0,\ldots,L,2L$ all have entries of absolute value at most $\epsilon$. By (4) take $t$ so late that the analogous vectors for $t$ are $\epsilon$-small in the first $b$ coordinates, and $\|q-u_{-2L}\|\le R+\epsilon$. This proves both estimates.

Set $x_L=(p+q)/2\in C$. For $0\le j\le L$ we have $2L-j\ge N$, so $T^{2L-j}x_L$ has distance at most $R/2+2\epsilon$ from *both* $T^{s-j}a$ and $T^{t-j}a$, by (2). In each coordinate at least one of those two vectors agrees with $u_{-j}$ to within $\epsilon$, whence

$$
\|T^{2L-j}x_L-u_{-j}\|\le R/2+3\epsilon.
$$

For $j\in J$ with $j\le L$, applying (2) at time $j$ gives

$$
\|T^{2L}x_L-T^j z\|\le\|T^{2L-j}x_L-z\|+e_j\le R/2+5\epsilon.
$$

Pass to a weakly convergent subsequence of $T^{2L}x_L$ as $L$ tends to infinity, with limit $y\in C$. For each fixed $j\in J$ the inequality holds eventually, so $\|y-T^j z\|\le R/2+5\epsilon$. We have not identified $T^jz$ with any coordinate of $u$.

For $n\ge 2N+H$ choose $j\in J\cap[n-N-H,n-N]$. Then $N\le n-j\le N+H$, and

$$
\|T^n z-T^{n-j}y\|\le\|T^j z-y\|+e_{n-j}\le R/2+6\epsilon.
$$

The finitely many vectors $T^m y$, $N\le m\le N+H$, have uniformly vanishing coordinate tails. Thus $E_z\le R/2+6\epsilon$. Since $z$ was fixed before $\epsilon$ was chosen, $E_z\le R/2$. ∎

### Proof of Theorem 1

Lemma 3 gives $\inf_{a\in K} E_a=0$. But by Lemma 2, for every $a\in K$ and $v,w\in K$, $\|v-w\|\le r_a(v)+r_a(w)=2E_a$. Thus $K=\{a\}$ and $E_a=0$, so $T^n a\to a$ in norm. If $T^m$ is continuous for some $m\ge1$, then $T^m a=\lim_n T^{m+n}a=a$. The constant subsequence $T^{qm+1}a=Ta$ now gives $Ta=a$.

∎

## AI Usage

OpenAI Dot developed the argument and drafted this note.

## References

1. B. Maurey. [Points fixes des contractions de certains faiblement compacts de $L^1$](https://www.numdam.org/article/SAF_1980-1981____A8_0.pdf#page=21). Séminaire d'analyse fonctionnelle, École Polytechnique, 1980–1981, Exp. VIII, Section 7.

2. M. A. Japón Pineda. [The fixed-point property in Banach spaces containing a copy of $c_0$](https://doi.org/10.1155/S1085337503203055). Abstr. Appl. Anal. 2003 (2003), 183–192.

3. A. Wiśnicki. [The super fixed point property for asymptotically nonexpansive mappings](https://doi.org/10.4064/fm217-3-5). Fund. Math. 217 (2012), 265–277.
