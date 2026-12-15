# The Minimum Degree Forcing a Highly Edge-Connected Subgraph

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Let $f(k)$ be the least minimum degree forcing a $(k+1)$-edge-connected subgraph in a simple graph. We prove that $f(k)-k\sim\sqrt{k\log_2 k}$. For bipartite graphs the additive term has the same order of growth. We use a linear degree deficit together with a second weight that decreases exponentially beyond a transition range. For the matching construction we vary the degree requirements in Krone's recursion and keep only a moving window of recent vertices active.

## 1. The threshold

All graphs are finite, simple and undirected. A $(k+1)$-edge-connected graph has at least two vertices and at least $k+1$ edges across every nontrivial bipartition of its vertices. Write $f(k)$ for the least integer $d$ such that every graph of minimum degree at least $d$ contains such a subgraph. Write $f_{\mathrm{bip}}(k)$ for the threshold restricted to bipartite graphs. Logarithms without a base are natural.

Krone [1] proved that $f(k)\le\lceil k+k^{1/2+\alpha}\rceil$ for every fixed $\alpha>0$ and all sufficiently large $k$, and constructed bipartite examples ruling out a uniform upper bound $k+C\sqrt{k}$. His construction already gives the lower order of magnitude below when its parameter grows with $k$. We give a larger lower bound for both classes, matching the upper bound asymptotically for unrestricted graphs. The upper bound uses a different weighting argument.

**Theorem 1.** Put $L=\sqrt{k\log_2 k}$. As $k\to\infty$,

$$
 f(k)-k\sim L,\qquad
 (1/\sqrt2-o(1))L\le f_{\mathrm{bip}}(k)-k\le f(k)-k .
$$

The leading constant for bipartite graphs is not determined here. The argument concerns edge connectivity, not vertex connectivity.

## 2. Two degree weights

Fix $\epsilon>0$. Put $S=(1+\epsilon)L/2$, and choose a constant $1<\lambda<2\log 2$ so close to $2\log 2$ that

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

## 3. A construction with a moving window

Use $q=1$ for unrestricted graphs and $q=2$ for bipartite graphs. Fix $0<\epsilon<1$ and choose

$$
 m=\left\lfloor(1-\epsilon)L/\sqrt q\right\rfloor,\qquad
 J=\left\lfloor (1-\epsilon)\frac{\log_2 k}{2}\right\rfloor .
$$

We will construct a graph of minimum degree at least $k+m$ that contains no $(k+1)$-edge-connected subgraph. We need two inequalities:

$$
 m\,2^J=o(k),\qquad \frac{m^2}{4J}+m<\frac{k}{2q}.       \tag{5}
$$

Both hold for large $k$ since $m^2/(4J)\le(1-\epsilon+o(1))k/(2q)$.

At each step we will add $q$ independent sets of the same size. Each new vertex receives a first increment to its degree across a small edge cut. Further increments come from new vertices at the next $J$ steps. By dropping older generations from consideration we can continue doubling the graph even when its order is much larger than $k$.

**Lemma 3.** There exist a positive integer $N$ and positive integers $t_1,\ldots,t_N\le m$ such that, writing $t_i=0$ for $i>N$,

$$
 \sum_{i=1}^J t_i\ge m,\qquad
 r_j:=m-\sum_{i=j+1}^{j+J}t_i>0,\qquad
 2qt_jr_j\le k\qquad (1\le j\le N).                     \tag{6}
$$

*Proof.* Choose the terms backwards, starting with a window of $J$ zeros. If its sum $z$ is less than $m$, prepend

$$
 t=\min\!\left\{m,\left\lfloor\frac{k}{2q(m-z)}\right\rfloor\right\},
$$

and discard the rightmost term from the window, not from the sequence. Stop when the sum in the window reaches or exceeds $m$. The new terms are positive for large $k$. Each is at least as large as the previous one: initially the window sum increases, and a term at least as large as its predecessor is also at least as large as the term discarded, so the sum stays nondecreasing.

An infinite run would therefore stabilize at an integer $t<m$ with $Jt<m$. The floor rule would then give

$$
 \frac{k}{2q}<(t+1)(m-Jt)\le\frac{m^2}{4J}+m,
$$

contrary to (5). Number the resulting terms from left to right, omitting the initial zeros. The final window gives the first inequality of (6); the window used to choose each term gives the other two. ∎

Start, as in Krone's construction [1], with five independent sets

$$
 X,\ B,\ A,\ B',\ X'
 \quad\text{of respective sizes}\quad
 m,\ k,\ k,\ k,\ m.
$$

Join consecutive sets completely, with no other edges. Call the result $G_0$. The vertices in $X\cup X'$ have degree $k$, and all others have degree at least $k+m$. No $(k+1)$-edge-connected subgraph can contain a vertex of degree at most $k$. Removing $X\cup X'$ and then $B\cup B'$ by this rule leaves an independent set. Thus $G_0$ has no such subgraph. Use one class of all vertices when $q=1$, and the two bipartition classes $X\cup A\cup X'$ and $B\cup B'$ when $q=2$. Each class has at least $k$ vertices.

At step $j$, call the following old vertices active:

- the copies of $X\cup X'$ if $j\le J$;
- the copies of all vertices introduced at steps $i$ with $\max(1,j-J)\le i<j$.

Add $t_j$ new vertices to each class of $G_{j-1}$, with no edges among the new vertices. Each new vertex chooses $k$ distinct old neighbors in its target class, including every active vertex of that class. The target is the unique class for $q=1$ and the opposite class for $q=2$.

Take two copies of this enlarged graph, keeping their class labels. From each new vertex in either copy add edges to $r_j$ distinct old vertices of its target class in the other copy. The result is $G_j$. It is simple, and bipartite if $q=2$. The choices are possible: at the start of step $j$ the original active vertices, if still active, number $2^{j-1}\cdot 2m\le 2^Jm$. In each class the active vertices from later generations number at most

$$
 \sum_{i=\max(1,j-J)}^{j-1}2^{j-i}t_i
 \le m(2^{J+1}-2).
$$

Indeed, the batch of size $t_i$ in any one class doubles at step $i$ and at every subsequent step through $j-1$. By (5) each class has fewer than $k$ active vertices and still has at least $k$ vertices in total.

The two copies are joined by just $2qt_jr_j\le k$ edges, so a $(k+1)$-edge-connected subgraph would lie entirely in one copy. There the new vertices have degree $k$, so it would already lie in $G_{j-1}$. This excludes such a subgraph at every step.

By step $\min(J,N)$ each copy of a vertex from $X\cup X'$ has gained at least $\sum_{i=1}^{\min(J,N)}t_i\ge m$ neighbors by (6). A vertex introduced at step $j$ starts with degree $k+r_j$ in $G_j$. At each step $j<i\le\min(j+J,N)$ its copies gain at least $t_i$ neighbors, since exactly one class targets their class. At the end of step $\min(j+J,N)$, before any such copy can become inactive, its degree is already at least

$$
 k+r_j+\sum_{i=j+1}^{\min(j+J,N)}t_i=k+m .
$$

Here the zero padding in (6) accounts for the last generations; no further steps are needed. All other vertices began with degree at least $k+m$. Letting $\epsilon$ tend to zero proves both lower estimates and completes the proof of Theorem 1.

## AI Usage

OpenAI Dot developed the proof and drafted this note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

[1] M. Krone, [Sufficient minimum degree conditions for the existence of highly connected or edge-connected subgraphs](https://arxiv.org/abs/2508.07997), arXiv:2508.07997, [v5 (2026), Theorems 5–6, pp. 10–12](https://arxiv.org/pdf/2508.07997v5#page=10).

