# The Bipartite Minimum-Degree Threshold for Edge Connectivity

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Let $f_{\mathrm{bip}}(k)$ be the least minimum degree forcing a $(k+1)$-edge-connected subgraph in a finite simple bipartite graph. We prove that $f_{\mathrm{bip}}(k)-k\sim c\sqrt{k\log_2 k}$, where $c$ is specified by an optimization over pairs of finite nonnegative sequences. We prove that $c$ is computable and $\sqrt{7/12}\le c\le\sqrt e/2$. In particular the coefficient is strictly smaller than that for unrestricted graphs. To extract the sequences from an arbitrary graph we follow one branch of its decomposition along small edge cuts. A random choice of branch controls both cumulative costs and edges to vertices removed many steps earlier.

## 1. A finite-sequence formulation

All graphs are finite, simple and undirected. A $(k+1)$-edge-connected graph has at least two vertices and more than $k$ edges across every nontrivial bipartition. Call a graph *admissible* if it contains no such subgraph. Krone [1] constructed admissible bipartite graphs of minimum degree at least $k+C\sqrt{k}$ for arbitrarily large $C$. For unrestricted graphs the threshold above $k$ is asymptotic to $L=\sqrt{k\log_2 k}$ [2]. Our proof for bipartite graphs is self-contained.

Fix positive integers $B,n$ and a sequence of pairs $(x_i,y_i)$ of nonnegative real numbers for $1\le i\le n$, extended by zeros at nonpositive indices. Write

$$
 X_i=\sum_{j=i-B}^{i-1}x_j,\qquad Y_i=\sum_{j=i-B}^{i-1}y_j,\qquad
 \Phi_i=x_i(1-Y_i)_++y_i(1-X_i)_+,
$$

where $z_+=\max(z,0)$. A sequence is successful if $\max(X_{n+1},Y_{n+1})\ge1$. Define

$$
 p_*=\inf (B+1)\max_{1\le i\le n}\Phi_i,                 \tag{1}
$$

where the infimum ranges over all $B,n$ and successful sequences. There is no graph parameter in (1).

**Theorem 1.** The constant $p_*$ is computable, $1/e\le p_*\le3/7$, and the bipartite minimum-degree threshold satisfies

$$
 \lim_{k\to\infty}\frac{f_{\mathrm{bip}}(k)-k}{\sqrt{k\log_2 k}}
 =\frac{1}{2\sqrt{p_*}}.
$$

The two coordinates count vertices in the respective classes, in units of the desired excess degree. A vertex of one class can improve the degree only of vertices of the other. This accounts for the opposite coordinate in each term of $\Phi_i$.

## 2. Bounds for the variational constant

**Lemma 2.** Every successful sequence has $(B+1)\max_i\Phi_i>1/e$.

*Proof.* Suppose instead that $a_j=e x_j(1-Y_j)_+$ and $b_j=e y_j(1-X_j)_+$ satisfy $a_j+b_j\le1/(B+1)$ for all $j$. Let $A_i,D_i$ be the sums of the preceding $B$ values of $a_j,b_j$, respectively, with zero padding. We prove by induction on $i$ that

$$
 X_i\le 1-e^{-A_i},\qquad Y_i\le 1-e^{-D_i}.
$$

This holds at $i=1$. For $i-B\le j<i$ with $j\ge1$, we have

$$
 D_j+\sum_{r=i-B}^j a_r\le D_j+A_j+a_j\le1,
$$

since $j-B\le i-B$. Hence the induction hypothesis gives

$$
 x_j\le a_j e^{D_j-1}\le a_j\exp\left(-\sum_{r=i-B}^j a_r\right).
$$

Summing these upper bounds gives a right Riemann sum for $e^{-t}$ on $[0,A_i]$, at most $1-e^{-A_i}$. The other bound follows by symmetry. Thus neither coordinate sum can reach one. ∎

**Lemma 3.** We have $p_*\le3/7$.

*Proof.* Take $B=3h$ and $p=3/7$. Alternate runs of $2h$ pairs of one color, then $2h$ of the other. At each step put mass $p/B$ divided by one minus the preceding opposite-color total into the chosen coordinate. Stop upon success; until then the denominator is positive and $\Phi_i=p/B$.

Suppose the process never stops. Each run consists of a vector of $2h$ masses. These vectors are entrywise nondecreasing from run to run: the opposite-color entries seen come only from the preceding run, and the update is increasing in each of those entries. Take the fictitious run before the first to be zero. Each run total is less than one. Write $z$ for the preceding total, $u=1-z$. The first $h$ positions see the whole preceding run. For the remaining $h$ positions the first $i=0,\ldots,h-1$ entries of that run have dropped out, respectively. Each of these entries is at most $p/(3hu)$ by monotonicity. Thus the new total is at least

$$
 \frac{p}{3u}+\frac{p}{3h}\sum_{i=0}^{h-1}\frac{1}{u+ip/(3hu)}
 \ge \frac{p}{3u}+u\log\left(1+\frac{p}{3u^2}\right),
$$

by the left Riemann sum for a decreasing function. This strictly exceeds $z=1-u$. Indeed for $w=p/(3u^2)$ it suffices to show $1+w+\log(1+w)>\sqrt{7w}$. Use $\log(1+w)\ge 2w/(2+w)$, obtained by differentiation. After squaring the required strict inequality follows from

$$
 (2+5w+w^2)^2-7w(2+w)^2=w^4+3w^3+w^2-8w+4>0.
$$

The polynomial on the right has second derivative at least two on $[0,\infty)$, value $37/256$ at $3/4$ and derivative $1/4$ there, so its minimum is at least $33/256$.

The nondecreasing totals would have a limit in $[0,1]$. The strict inequality and continuity exclude any limit below one, and the term $p/(3u)$ excludes one. The sequence therefore succeeds in finite time. Its cost is $(1+1/B)p$; let $h$ tend to infinity. ∎

## 3. Realizing a sequence by bipartite graphs

Fix $0<a<1/(2\sqrt{p_*})$ and take a successful sequence with

$$
 4a^2(B+1)\max_i\Phi_i<1-\alpha
$$

for some $\alpha>0$. By symmetry suppose $Y_{n+1}\ge1$. Put $m=\lceil aL\rceil$,

$$
 b=\left\lfloor\frac{(1-\alpha)\log_2 k}{2(B+1)}\right\rfloor,\qquad
 J=(B+1)b.
$$

The sequence and $\alpha$ are fixed while $k$ tends to infinity.

As in Krone's example [1], start with five independent sets of sizes $m,k,k,k,m$ in that order, joining consecutive sets completely and adding no other edges. Put the first, third and fifth sets in the left class. The two end sets, called the seeds, are in the left class and have degree $k$; all other vertices have degree at least $k+m$. The graph is admissible: successively delete the two end sets and their neighbors, each of degree at most $k$ at deletion, leaving an independent set.

Process blocks in reverse order $n,n-1,\ldots,1$, each for $b$ steps. At each step of block $i$, introduce

$$
 l_i=\lceil m x_i/b\rceil,\qquad r_i=\lceil m y_i/b\rceil
$$

new vertices on the left and right, respectively, with no edges among them. The active old vertices are the copies of seeds during the first $J$ steps, and all copies of vertices born within the preceding $J$ steps. Join each new vertex to $k$ distinct old vertices of the opposite class, including every active vertex of that class.

Now take two copies of the resulting graph with the same class labels. From each new left vertex of either copy join edges to $d_i=\lceil m(1-Y_i)_+\rceil$ distinct old right vertices in the other copy. Similarly give each new right vertex $e_i=\lceil m(1-X_i)_+\rceil$ old left neighbors in the other copy. These edges are all distinct, and their number is

$$
 2(l_id_i+r_ie_i)
 \le \frac{2m^2}{b}\Phi_i+O(m)
 \le \left(\frac{4a^2(B+1)\max_j\Phi_j}{1-\alpha}+o(1)\right)k<k.
$$

The bound is uniform since the sequence is fixed. A $(k+1)$-edge-connected subgraph would have to stay in one copy, where the new vertices have degree $k$. Thus admissibility is preserved. The choices of neighbors are possible: both classes have at least $k$ vertices, and in each class at most $O(m2^J)=o(k)$ are active. Indeed a cohort from $s$ steps earlier has at most $O(m)2^s$ copies, and $\sum_{s=1}^J2^s<2^{J+1}$.

Every vertex born in block $i$ stays active throughout the next $\min(B,i-1)$ complete blocks, since these and its own block have at most $J$ steps altogether. Thus a new left vertex, starting at degree $k+d_i$, gains at least $mY_i$ additional neighbors before becoming inactive or reaching the end. The right class has the symmetric guarantee. The seeds gain at least $mY_{n+1}\ge m$ neighbors in the first $\min(B,n)$ blocks. Only this last assertion needs success, which explains why one coordinate reaching one suffices. The final graph has minimum degree at least $k+m$. This proves the lower bound in Theorem 1.

## 4. Following a decomposition along small edge cuts

Fix $a>0$ and suppose that for arbitrarily large $k$ there is an admissible bipartite graph $G$ of minimum degree at least $k+M$, where $M=aL$. We will show $p_*\le1/(4a^2)$. Fix $0<\eta,\delta<1/10$. For this direction choose

$$
 J=\left\lceil\frac{(1+\delta)\log_2 k}{2}\right\rceil,\qquad
 C>40/\delta,\qquad T=\left\lceil\frac{4Ck}{\eta M}\right\rceil.
$$

Let $B\ge2$ be any sufficiently large fixed integer, and take $b=\lceil J/B\rceil$. All errors below are uniform in the size of $G$ and in the depth of the decomposition. They tend to zero with $k$ for the indicated fixed parameters.

A step starts at an induced subgraph $F$ of order greater than $k$. The root is $G$. Peel vertices of current degree at most $k$ one at a time until no such vertex remains, recording the set $P_i$ removed at step $i$. The two classes of $G$ are inherited throughout. Write $l_i,r_i$ for the left and right sizes of $P_i$, respectively, and $t_i=l_i+r_i$. In the residual graph choose a cut with at most $k$ edges and take the induced graphs on its two sides as children. We will justify these operations at the nodes we use. All choices other than that of the child to follow can be fixed in advance by any deterministic rule.

At step $i$ let $U_i,V_i$ be the sums of the left and right sizes at the preceding $J$ steps on this branch, using zero padding at the start. We seek a path terminating just after a step with

$$
 \max(U_{i+1},V_{i+1})\ge(1-\eta)M.                         \tag{2}
$$

Before this happens put

$$
 H_i^L=M-V_i,\qquad H_i^R=M-U_i,\qquad
 \tau_i=(l_i H_i^L+r_i H_i^R)/k .
$$

Both $H_i^L,H_i^R$ exceed $\eta M$. The following lemma controls the cost of reaching (2).

**Lemma 4.** For all sufficiently large $k$ there exists a path ending at the first occurrence of (2), with $t_i<T$ on the path and

$$
 \sum_{i\in I}\tau_i\le(1/2+4\delta)b                         \tag{3}
$$

for every interval $I$ of at most $b$ consecutive steps on the path.

*Proof.* We first specify a deficit at each node. Put $R=\sqrt{k}(\log k)^{1/4}$ and define

$$
 \psi(z)=
 \begin{cases}
 0 & z\le0,\\
 z^2/(2R) & 0<z<R,\\
 z-R/2 & z\ge R.
 \end{cases}
$$

For $v\in F$ let $c_i(v)$ count its neighbors in the union of the preceding $J$ peeled sets, measured in $G$. Define

$$
 z_i(v)=k+M-d_F(v)-c_i(v),\qquad
 D_i=\frac1k\sum_{v\in F}\psi(z_i(v)).
$$

We have $D_1=0$. We will continue only at nodes with $D_i\le C$ that have not yet reached (2).

*One step.* Fewer than $T$ vertices can be peeled. Otherwise each of the first $T$ has initial degree at most $k+T$ and credit at most $(1-\eta)M$. These vertices alone contribute at least $T(\eta M-T-R)/k>C$ for large $k$. Thus the residual graph is nonempty and has minimum degree at least $k+1$. Being admissible it has a cut with at most $k$ edges. Both sides have order greater than $k$: a side of size $s\in[1,k]$ has at least $s(k+2-s)>k$ edges leaving it. This justifies the decomposition.

A peeled left vertex has $c_i(v)\le V_i$ and a peeled right vertex has $c_i(v)\le U_i$. Applying $\psi(z)\ge z-R$ gives

$$
 \frac1k\sum_{v\in P_i}\psi(z_i(v))
 \ge \tau_i-\frac{T(T+R)}k=\tau_i-o(1).
                                                               \tag{4}
$$

In particular $\tau_i\le D_i+o(1)$.

Let $D^0,D^1$ be the two child deficits computed provisionally, adding the credit for $P_i$ but not yet removing credit for $P_{i-J}$ if $i>J$. Then

$$
 D^0+D^1\le D_i+1-\tau_i+o(1).                              \tag{5}
$$

Indeed peeling exactly trades degree for provisional credit at every surviving vertex. Across the cut, each incidence increases $z$ by one. Since $0\le\psi'\le1$, we have the preliminary bound $D^0+D^1\le C+2$. At the provisional child values of $z$, at most $2k(C+2)/(R\gamma^2)=o(\sqrt{k})$ vertices have $\psi'(z)>\gamma=(\log k)^{-1/16}$, because $\psi(z)\ge R\psi'(z)^2/2$. By simplicity only $o(k)$ cut edges have two such endpoints. Each other edge costs at most $1+\gamma$ before division by $k$, by monotonicity of the derivative. This and (4) prove (5).

*Choosing a branch.* Allow children whose provisional deficit is at most $C-\delta$. By (5) at least one is allowed. Choose uniformly among the allowed children. Let $D'$ denote the provisional deficit selected and $\xi_i$ its difference from its conditional mean given the branch so far. This mean is at most $(D^0+D^1)/2$, since an excluded child has the larger deficit. Also $|\xi_i|\le C+2$.

Pass to the actual child deficit $D_{i+1}=D'+E_i$, where $E_i\ge0$ is the increase on forgetting $P_{i-J}$, and $E_i=0$ for $i\le J$. Reject the path at this step if either

$$
 E_i>\delta,\qquad\text{or}\qquad
 \sum_{j\in I}\xi_j>\delta b
 \quad\text{for some interval $I$ of length at most $b$ ending at $i$.} \tag{6}
$$

Otherwise $D_{i+1}\le C$. We stop successfully if (2) holds after this nonrejected step. At each nonrejected step, by (5),

$$
 D_{i+1}\le (D_i+1-\tau_i)/2+\xi_i+2\delta.
$$

Since $\tau_i\le D_i+\delta$ by (4), it follows that

$$
 2\tau_i\le1+5\delta+2(D_i-D_{i+1})+2\xi_i.
$$

Summing over any interval of at most $b$ nonrejected steps gives at most $(1+7\delta)b+2C$ on the right. As $b\to\infty$ this proves (3) on any successful path.

*Cost of forgetting.* Suppose there is no successful path. Conditional on any surviving history through step $\max(0,i-J-1)$, we bound the probability of reaching step $i$ without earlier rejection and being rejected there. First consider $E_i>\delta$ with $i>J$. The history fixes the starting node of step $i-J$ and hence $P_{i-J}$. All possible child sets reached just after step $i$ below that node are disjoint, since each branch split is into disjoint vertex sets. At such a child the increase $E_i$ is at most $1/k$ times the number of edges to $P_{i-J}$. These edges over all such children total at most $k|P_{i-J}|$, since the other endpoints survived the peeling at step $i-J$ and each peeled vertex had current degree at most $k$. Thus at most $T/\delta$ of the child sets can have $E_i>\delta$.

When exactly one child is allowed, (5) implies $D_i>C-2$ and the selected provisional deficit is at most $1+\delta+o(1)$. Upon nonrejection the new deficit is then less than two. At any nonrejected step the deficit rises by at most two, by (5) and $E_i\le\delta$. Hence two forced choices along the path are separated by at least $C/3$ steps, including when the latter choice is at the rejection step. The conditional probability of any particular path of $J+1$ choices reaching the last step is therefore at most

$$
 2^{\,1-(1-3/C)(J+1)}.
$$

Multiplying by $T/\delta$ bounds the conditional probability of rejection due to forgetting by $O(k^{-\rho})$ for some $\rho>0$, since $(1-3/C)(1+\delta)>1$ and $T=O(\sqrt{k})$.

*Fluctuations and survival.* For the second event in (6), extend the centered increments by zero after rejection. They remain martingale differences. Each interval tested lies after the conditioning history, since $b\le J+1$. Conditional on that history, the bounded-increment martingale inequality and a union bound give probability at most

$$
 b\exp\left(-\frac{\delta^2 b}{2(C+2)^2}\right)
$$

for the second event. Here one may use the elementary bound $\mathbb E(e^{s\xi_i}\mid\text{past})\le e^{s^2(C+2)^2/2}$, by the chord bound for the exponential and $\cosh x\le e^{x^2/2}$, and iterate. This probability is also polynomially small in $k$ for fixed $B$.

Let $p_i$ be the probability of surviving the first $i$ steps, $p_0=1$. Under our supposition there is no way to stop except rejection. The two preceding estimates give, for $q=o(1/J)$ uniform in $i$,

$$
 p_i\ge p_{i-1}-q\,p_{\max(0,i-J-1)} .
$$

Take $u=1/(2(J+1))$. Inductively $p_i\ge(1-u)p_{i-1}$, since the earlier inequalities give $p_{\max(0,i-J-1)}\le(1-u)^{-J}p_{i-1}\le2p_{i-1}$ and $2q\le u$. This gives positive survival probability at every depth, impossible because the graph is finite and each child has strictly smaller order. The required path exists. ∎

## 5. Reading off a successful sequence

Increase the fixed $B$ if necessary so that $bT\le\eta M$ for all sufficiently large $k$. This is possible since

$$
 \frac{bT}{M}\longrightarrow \frac{2C(1+\delta)}{B\eta a^2}.
$$

Take the path from Lemma 4. Divide it into consecutive blocks of $b$ steps starting from the end, so only the *first* block can be short. Number the blocks in chronological order $1,\ldots,n$. Put $M'=(1-2\eta)M$ and for each block $j$ let

$$
 x_j=\frac1{M'}\sum_{i\in j}l_i,\qquad
 y_j=\frac1{M'}\sum_{i\in j}r_i ,
$$

where $i\in j$ indicates steps belonging to that block. The last $B$ blocks contain the last $J$ steps, or the whole path if it is shorter, because $Bb\ge J$. By (2) the sequence is successful.

For a step $i$ in block $j$, the preceding $J$ steps lie in the preceding $B$ blocks and the earlier part of block $j$. The latter part contributes at most $bT$ vertices. Thus

$$
 V_i\le M'Y_j+bT,\qquad U_i\le M'X_j+bT.
$$

Since $M-M'\ge bT$ and both $H_i^L,H_i^R$ are positive, we have

$$
 M'(1-Y_j)_+\le H_i^L,\qquad M'(1-X_j)_+\le H_i^R.
$$

Consequently (3) gives

$$
 M'^2\Phi_j\le k\sum_{i\in j}\tau_i\le(1/2+4\delta)bk .
$$

By (1), first taking $k$ to infinity along the given sequence of graphs yields

$$
 p_*\le\left(1+\frac1B\right)
 \frac{(1+8\delta)(1+\delta)}{4(1-2\eta)^2a^2}.
$$

We can take $B$ arbitrarily large at fixed $\eta,\delta,C$, and then let $\eta,\delta$ tend to zero. This proves $p_*\le1/(4a^2)$. Together with the graph construction this proves the limit in Theorem 1.

## 6. Computing the constant to arbitrary precision

**Lemma 5.** For an integer $d\ge2$, put $B=d^2$. Let $q_B$ be the minimum cost $(B+1)\max_i\Phi_i$ of a successful sequence with this window and both coordinates in $\{0,1/B^2,\ldots,1\}$. Then $q_B$ is computable by a finite search and

$$
 p_*\le q_B\le\frac{1+1/B}{(1-1/d)^2}\,p_*+\frac{2(B+1)}{B^2}.
$$

*Proof.* A state records the last $B$ pairs, initially all zero. Appending a pair and dropping the oldest gives a directed edge weighted by $(B+1)\Phi_i$, computed before the drop. Success is a property of the final state. Thus $q_B$ is the smallest rational edge weight for which a successful state is reachable using edges of at most that weight. In particular $q_B\ge p_*$.

Take any successful sequence of window $A$ and cost $p<1/2$; by Lemma 3 such costs approach $p_*$. Split each pair into $r$ identical pairs, each divided by $r$, and take window $A'=(A+1)r-1$. At every substep the preceding window includes all $Ar$ substeps of the preceding $A$ pairs (zero padded), since at most $r-1$ substeps of the current pair precede it. The final window likewise contains the last $A$ pairs in full. Thus success is preserved and each refined cost $\Phi_i$ is at most $p/(A'+1)$.

Stop just after the first step at which a window sum reaches or exceeds $s=1-1/d$. Up to and including that step the two sums before each step are below $s$, so the sum of each refined pair is at most $dp/(A'+1)$. From the end, group the retained steps into blocks of length $b=\lceil A'/B\rceil$. Only the first block may be shorter. Replace each block by its two totals divided by $s$. This sequence succeeds: the last $B$ blocks cover the last $A'$ steps, or the whole sequence if there are at most $B$ blocks.

For each refined step, the preceding $A'$ steps lie in the preceding $B$ blocks and its own block's earlier part, allowing zero padding. Indeed either all $B$ preceding blocks have full length or they already include the entire earlier history. The mass of the earlier part of the current block is at most $bdp/(A'+1)<1/d$ for sufficiently large $r$, since $bdp/(A'+1)\to p/d$. If $Y$ is the sum of the preceding $B$ rescaled right coordinates, the refined right sum $V$ thus satisfies $V\le sY+1/d$, so $s(1-Y)_+\le1-V$. Similarly for the other coordinate. Since the block totals are divided by $s$, multiplication and summation give $s^2\Phi_{\mathrm{block}}\le\sum_{i\in{\mathrm{block}}}\Phi_i\le bp/(A'+1)$.

Finally cap every coordinate at one and round up to the grid. Capping does not change any sum truncated at one, and rounding cannot decrease such sums, so success is preserved and the factors multiplying the coordinates in $\Phi$ cannot increase. The coordinates themselves increase by at most $1/B^2$ each and both factors are in $[0,1]$. Thus

$$
 q_B\le \frac{(B+1)bp}{s^2(A'+1)}+\frac{2(B+1)}{B^2}.
$$

Let $r$ tend to infinity and then $p$ to $p_*$ to obtain the claim. ∎

The lemma gives rational bounds converging to $p_*$, proving the remaining assertion of Theorem 1. The search is finite but need not be practical.

## AI Usage

OpenAI Dot developed the proof and drafted this note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

[1] M. Krone, [Sufficient minimum degree conditions for the existence of highly connected or edge-connected subgraphs](https://arxiv.org/abs/2508.07997), arXiv:2508.07997, [v5 (2026), Theorems 5–6, pp. 10–12](https://arxiv.org/pdf/2508.07997v5#page=10).

[2] A. Kravatskiy, [The Minimum Degree Forcing a Highly Edge-Connected Subgraph](https://github.com/alexlegeartis/OpenSmallProblems/tree/main/results/combinatorics-and-graph-theory/minimum-degree-edge-connectivity-threshold), OpenSmallProblems, 15 December 2026.

