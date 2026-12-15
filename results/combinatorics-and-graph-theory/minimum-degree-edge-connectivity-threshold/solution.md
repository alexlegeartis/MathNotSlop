# The Minimum Degree Forcing a Highly Edge-Connected Subgraph

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Let $f(k)$ be the least minimum degree forcing a $(k+1)$-edge-connected subgraph in a simple graph. We prove that $f(k)-k$ has order $\sqrt{k\log k}$. More precisely, relative to $\sqrt{k\log_2 k/2}$ the lower and upper constants are $1$ and $\sqrt2$. We use a linear degree deficit together with a second weight that decreases exponentially beyond a transition range. The lower bound varies the degree requirements in Krone's recursive construction.

## 1. The threshold

All graphs are finite, simple and undirected. A $(k+1)$-edge-connected graph has at least two vertices and at least $k+1$ edges across every nontrivial bipartition of its vertices. Write $f(k)$ for the least integer $d$ such that every graph of minimum degree at least $d$ contains such a subgraph. Write $f_{\mathrm{bip}}(k)$ for the threshold restricted to bipartite graphs. Logarithms without a base are natural.

Krone [1] proved that $f(k)\le\lceil k+k^{1/2+\alpha}\rceil$ for every fixed $\alpha>0$ and all sufficiently large $k$, and constructed bipartite examples ruling out a uniform upper bound $k+C\sqrt{k}$. His construction already gives the lower order of magnitude below when its parameter grows with $k$. We include the rounding for all large $k$ and a larger constant for unrestricted graphs. The upper bound uses a different weighting argument.

**Theorem 1.** Put $L=\sqrt{k\log_2 k/2}$. As $k\to\infty$,

$$
 (1-o(1))L\le f(k)-k\le(\sqrt2+o(1))L,\qquad
 (1/\sqrt2-o(1))L\le f_{\mathrm{bip}}(k)-k\le f(k)-k .
$$

The theorem determines the order of the additive term, not its leading constant. The argument concerns edge connectivity, not vertex connectivity.

## 2. Two degree weights

Fix $\epsilon>0$. Put $S=(1+\epsilon)L/\sqrt2$, and choose a constant $1<\lambda<2\log 2$ so close to $2\log 2$ that

$$
 \lambda S^2/k>(1/2+c)\log k
$$

for some fixed $c>0$. We prove that minimum degree at least $k+2S$ suffices for all sufficiently large $k$. Write $g=\log\log k$, $\beta=1/g$ and $s(v)=(d(v)-k)_+$, where $z_+=\max(z,0)$. Our first weight is $x(s)=(S-s)_+/k$.

We need a second nonincreasing weight $y$. To specify it, set

$$
 a=\frac{g}{\sqrt{k}},\quad b=\frac1{\lambda S g^3},\quad
 p=S+3g\sqrt{k},\quad h=p+kg^3(a-b),\quad r=\lambda S/k.
$$

For large $k$ we have $0<b<a$ and $h=S+o(S)$. Define

$$
 w(s)=
 \begin{cases}
 a & 0\le s\le p,\\
 a-(s-p)/(kg^3) & p<s<h,\\
 b\exp(-r(s-h)) & s\ge h,
 \end{cases}
 \qquad \nu=w(2S),\qquad y(s)=(w(s)-\nu)_+.
$$

Since $r(2S-h)=\lambda S^2/k-o(\log k)$, we have $\nu=o(k^{-1-c/2})$. The slope of $w$ has magnitude at most $1/(kg^3)$, and the slope of $\log w$ has magnitude at most $r$, using $rb=1/(kg^3)$. Thus for every increment $d\ge0$,

$$
 y(s+d)\ge y(s)-\frac d{kg^3},
 \qquad y(s+d)\ge e^{-rd}y(s)-\nu rd.           \tag{1}
$$

For the second inequality use $w(s+d)\ge e^{-rd}w(s)$ and $1-e^{-rd}\le rd$. In graph $G$ write $X(G)=\sum_v x(s(v))$ and $Y(G)=\sum_v y(s(v))$.

**Lemma 2.** For all sufficiently large $k$, every graph $G$ of order greater than $k$ containing no $(k+1)$-edge-connected subgraph satisfies

$$
 Y(G)+\beta\ \ge\ \exp(-\lambda X(G)).           \tag{2}
$$

*Proof.* We induct on the order, with all error estimates uniform in that order. Put

$$
 T=\left\lceil 4(k/S)\log g\right\rceil.
$$

Peel vertices of current degree at most $k$ until none remain or $T$ have been removed. If $T$ vertices are removed, their original degrees are at most $k+T$ and

$$
 X(G)\ge T(S-T)/k\ge 3\log g.
$$

This suffices for (2). Otherwise write $t<T$ for the number peeled. Since $T=o(k)$, the remaining graph $H$ is nonempty and has minimum degree greater than $k$. There is a cut of at most $k$ edges into induced sides $A,B$. Each side has order greater than $k$: a side of order $z\in[1,k]$ would have at least $z(k+2-z)>k$ edges leaving it. Thus (2) holds for both children.

Write $X_*=X(A)+X(B)$ and $Y_*=Y(A)+Y(B)$, and set $\tau=tS/k$. Restoring the cut and then the peeled vertices gives

$$
 Y(G)\ge e^{-\lambda\tau}Y_* -o(\beta).         \tag{3}
$$

Indeed the cut has at most $2k$ endpoint incidences and costs at most $2/g^3$ by (1). When the peeled vertices return, every old degree increases by at most $t$ and their total increase is at most $kt$, since each peeled vertex had degree at most $k$ when removed. The second inequality of (1) therefore costs at most $\nu rkt=O(\nu k\log g)=o(\beta)$ beyond the exponential factor. This use of total increase avoids an error proportional to the order of the graph.

Assume $Y(G)<1$, since otherwise we are done. We next prove

$$
 X(G)\ge (X_*-1)_+ +\tau-o(1).                 \tag{4}
$$

Let $U$ be the vertices in $A,B$ with positive initial $x$-weight, before restoring the cut. At most $2\sqrt{k}/g$ vertices gain more than $g\sqrt{k}$ incident edges from the cut. Every other member of $U$ finishes with $s\le S+g\sqrt{k}+T\le p$, so contributes $a-\nu$ to $Y(G)$. Hence $|U|=O(\sqrt{k}/g)$. A cut edge can lower $X$ by at most $1/k$ unless both ends lie in $U$. By simplicity at most $|U|^2=o(k)$ edges have this exception, so restoring the cut costs at most $1+o(1)$. Subsequent losses on old vertices are at most $t|U|/k=o(1)$. The peeled vertices themselves contribute at least $t(S-t)/k=\tau-o(1)$. This proves (4).

By induction and the arithmetic-geometric mean inequality,

$$
 Y_*\ge 2e^{-\lambda X_*/2}-2\beta.
$$

If $X_*>\lambda^{-1}\log g+2$, then (4) alone gives (2). Otherwise $\beta=o(e^{-\lambda X_*/2})$, so (3) implies

$$
 Y(G)+\beta\ge(2-o(1))e^{-\lambda\tau-\lambda X_*/2}.
$$

The ratio of this lower bound to $e^{-\lambda X(G)}$ is at least

$$
 (2-o(1))\exp\!\left(\lambda\big((X_*-1)_+-X_*/2\big)\right)
 \ \ge\ (2-o(1))e^{-\lambda/2}>1 .
$$

Here $\lambda<2\log 2$ is essential. This completes the induction. ∎

Minimum degree at least $k+2S$ gives $X=Y=0$, contradicting (2). Letting $\epsilon$ tend to zero proves the upper estimate.

## 3. A recursive lower bound

Fix $0<\epsilon<1$ and put $m=\lfloor(1-\epsilon)L\rfloor$. We construct a graph of minimum degree at least $k+m$ with no $(k+1)$-edge-connected subgraph. As in Krone's construction [1], we begin with five independent sets

$$
 X,\ B,\ A,\ B',\ X'
 \quad\text{of respective sizes}\quad
 m,\ k,\ k,\ k,\ m.
$$

Join consecutive sets completely, with no other edges. Denote this graph by $G_0$ and mark $U_0=X\cup X'$. Marked vertices have degree $k$, and all others have degree at least $k+m$. No $(k+1)$-edge-connected subgraph can use a vertex of degree at most $k$. Removing the marked vertices, then $B\cup B'$ for the same reason, leaves an independent set.

We will choose positive integers $t_1,\ldots,t_J$ satisfying

$$
 r_j=\sum_{i=1}^j t_i,\qquad r_J=m,\qquad 2t_jr_j\le k,\qquad
 3m\,2^J\le k.                                      \tag{5}
$$

At step $j$ add an independent set $Y_j$ of size $t_j$ to $G_{j-1}$. Join each new vertex to a set of $k$ old vertices containing all the marked vertices. Take two disjoint copies of this enlarged graph. From each new vertex in either copy add edges to $r_j$ distinct old vertices of the other copy. This yields $G_j$. Mark all previously marked and all new vertices in both copies. The number $u_j$ of marks satisfies

$$
 u_j=2u_{j-1}+2t_j,\qquad
 2^{-j}u_j=2m+\sum_{i=1}^j 2^{1-i}t_i\le3m.
$$

Thus at every step there are at most $k$ marks and at least $k$ old vertices, as required.

The graph remains simple and has no $(k+1)$-edge-connected subgraph. Indeed such a subgraph cannot cross the cut of size $2t_jr_j$; within one copy it cannot use a new vertex, by the degree condition. On the other hand, in $G_j$ every mark has degree at least $k+r_j$: the new vertices have exactly that degree and the previous marks have each gained at least $t_j$ neighbors. Unmarked vertices retain their original lower bound. Hence $G_J$ has minimum degree at least $k+m$.

**Lemma 3.** For all sufficiently large $k$ the parameters in (5) exist.

*Proof.* Construct the sequence backwards, starting with $r=m$. While $r>0$, record

$$
 (t,r),\qquad t=\min\{r,\lfloor k/(2r)\rfloor\},
$$

then replace $r$ by $r-t$. The steps are positive for large $k$. Reading the pairs in reverse gives $(t_j,r_j)$ with the required prefix sums and cut sizes.

For $r\ge R=\sqrt{k}(\log k)^{1/4}$ one step decreases the square of the residual by at least

$$
 2rt-t^2\ \ge\ k-2m-\frac{k^2}{4R^2}=k(1-o(1)).
$$

Below $R$ every step except possibly the last subtracts at least $\lfloor k/(2R)\rfloor$, so this range costs $O(\sqrt{\log k})$ steps. Consequently

$$
 J\le (1+o(1))m^2/k+O(\sqrt{\log k})
 \le \left(\frac{(1-\epsilon)^2}{2}+o(1)\right)\log_2 k.
$$

In particular $3m\,2^J=o(k)$, proving the last inequality of (5). ∎

## 4. Bipartite graphs

For the bipartite version, take $m=\lfloor(1-\epsilon)L/\sqrt2\rfloor$ and use Krone's fixed target for every new vertex. Set $u=\lfloor k/(2m)\rfloor$, $J=\lceil m/u\rceil$, and let $t_1,\ldots,t_J$ be blocks of size $u$ summing to $m$, with the last shortened as necessary. Now

$$
 J=(1+o(1))\,2m^2/k
 =\left(\frac{(1-\epsilon)^2}{2}+o(1)\right)\log_2 k.
$$

Start again with $G_0$, and keep marked only the copies of $X\cup X'$. They remain in one bipartition class, the one containing $A$, and number at most $2m\,2^J=o(k)$. Put all new vertices in the other class, and choose their $k$ old neighbors in the marked class, including every mark. Across the cut join each new vertex to $m$ distinct old vertices of that same marked class in the other copy. The cut has at most $2um\le k$ edges. The previous argument excludes a $(k+1)$-edge-connected subgraph. Each new vertex immediately has degree $k+m$, and every mark gains at least $\sum_j t_j=m$ neighbors by the end. This proves the bipartite lower estimate and completes the proof of Theorem 1.

## AI Usage

OpenAI Dot developed the proof and drafted this note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

[1] M. Krone, [Sufficient minimum degree conditions for the existence of highly connected or edge-connected subgraphs](https://arxiv.org/abs/2508.07997), arXiv:2508.07997, [v5 (2026), Theorems 5–6, pp. 10–12](https://arxiv.org/pdf/2508.07997v5#page=10).

