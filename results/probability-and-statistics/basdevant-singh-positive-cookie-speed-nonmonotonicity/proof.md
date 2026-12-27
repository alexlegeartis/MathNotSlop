::: slopquestion
Is limiting speed nondecreasing under coordinatewise increase of the cookie environment, or can it decrease as suggested by Basdevant and Singh?
:::

# 1. Two strictly positive environments {#two-strictly-positive-environments .unnumbered}

Consider a rooted $b$-ary tree with the root its own parent. On the first $M$ visits to any vertex, successive cookie strengths $p_1,\ldots,p_M$ determine the total probability of moving away from the root (uniformly among the $b$ children); on subsequent visits this is $q$. Otherwise the walk moves toward the parent. The partial order compares $(p_1,\ldots,p_M;q)$. Denote the limiting radial speed by $v(\mathcal C)$ when it exists.

**Theorem.** On the binary tree with four cookies, set $$\begin{gathered}q=99/100,\quad p_*=(11-\sqrt{89})/2,\\
 \begin{split}
 \mathcal C^-_\epsilon&=(\epsilon/2,\epsilon/2,\epsilon/2,\epsilon/2;q),\\
 \mathcal C^+_\epsilon&=(p_*,1/2,\epsilon,\epsilon;q).
 \end{split}\end{gathered}$$ For all sufficiently small $\epsilon>0$, both environments have strictly positive deterministic limiting speeds, every cookie in $\mathcal C^+_\epsilon$ is strictly larger than its counterpart in $\mathcal C^-_\epsilon$, yet $$v(\mathcal C^-_\epsilon)>1/25>v(\mathcal C^+_\epsilon)>0.$$ Indeed $v(\mathcal C^+_\epsilon)\to0$ as $\epsilon\downarrow0$, while the lower bound is uniform for $0<\epsilon\le10^{-3}$.

By Theorem 1.2(b) of [@basdevantsingh], $q\ge b/(b+1)$ ensures transience for all cookie strengths. Both positive environments thus have deterministic positive limiting speeds by their Theorem 1.3. We must prove only their strict speed separation.

# 2. A finite fresh-trial upper bound {#a-finite-fresh-trial-upper-bound .unnumbered}

Fix integer $L\ge1$. Start the first trial at the first visit to any previously unvisited nonroot vertex. If trial $i$ starts at time $S_i$ at fresh vertex $x$, let its endpoint $T_i$ be the earlier of $S_i+L$ and the first subsequent visit to the parent of $x$. Define $$R_{L,i}=T_i-S_i,\qquad H_{L,i}=\max_{S_i\le t\le T_i}(|X_t|-|x|).$$ Thus $1\le R_{L,i}\le L$ and $0\le H_{L,i}\le L$. Take $S_{i+1}$ to be the first time $t\ge T_i$ at which the vertex is newly visited. This permits $S_{i+1}=T_i$ when the trial truncates on arrival at a fresh vertex; the endpoint's outgoing choice has not been made.

All starts and endpoints are stopping times. In a transient walk they are all finite, since durations are bounded and the walk eventually leaves any finite explored region. At $S_i$ the entire descendant subtree of $x$ is unvisited. Conditional on the walk history at that arrival, the stack entries in it are still independent and have the common original law; the trial stops before using any entries outside the subtree. Only actual stack entries used in a trial need be exposed. A later fresh subtree may therefore be contained in an earlier abstract descendant subtree without compromising independence. Earlier trial pairs are measurable at $S_i$, so $(R_{L,i},H_{L,i})$ are iid.

If $N(n)$ trials have begun by time $n$, no new vertices are found in the intervening gaps. Each trial attaches a new explored subtree by one edge to a previously visited vertex, increasing the largest explored depth by at most $1+H_{L,i}$, even during an unfinished trial. Durations of trials already completed are at most the elapsed time. Thus $$|X_n|\le \sum_{i\le N(n)}(1+H_{L,i}),\qquad
 n\ge\sum_{i<N(n)}R_{L,i}.$$ As $n\to\infty$, $N(n)\to\infty$ almost surely. By the iid strong law, for every transient cookie environment, $$\tag{1}
 \limsup_n |X_n|/n\le\frac{\mathbb E(1+H_L)}{\mathbb E R_L}.$$ For fixed $L$ both expectations are continuous functions of the cookie strengths and $q$, including zero cookie strengths. They are expectations of bounded functions of paths of length at most $L$ in a finite-radius tree; each path probability is a product of transition probabilities. Also $\mathbb E R_L\ge1$. This is finite-horizon continuity, not an assumption of continuity of limiting velocity.

# 3. Slow larger cookies via the critical boundary {#slow-larger-cookies-via-the-critical-boundary .unnumbered}

Take $\mathcal C^+_0=(p_*,1/2,0,0;q)$. In Proposition 1.8 of [@basdevantsingh] on the binary tree, the two-type matrix is $$P_1=\begin{pmatrix}p_1/2&p_1p_2/4\\ (p_1+p_2-p_1p_2)/2&p_1p_2/4\end{pmatrix}.$$ For $p_2=1/2$, $\det(I-2P_1)=1-11p_1/8+p_1^2/8$, so $p_*$ is a root. Both diagonal entries of $2P_1$ are below one, and off-diagonal entries strictly positive. Eigenvalue one therefore has a strictly positive eigenvector and is the Perron eigenvalue. Thus $\rho(P_1)=1/2$, the critical parameter of Proposition 1.9 in the source.

In the proof of that proposition (their Proposition 6.5), complete fresh-subtree excursions are described by a critical two-type branching process and are finite almost surely. Writing $R$ for duration and $\Lambda$ for its type-weighted population, the source proves $R=2\Lambda-1$ and $$\tag{2}
 \mathbb P(R>x)\sim c_R x^{-1/2},\qquad c_R>0.$$ We also need the classical height-tail order. A type-$i$ vertex, $i\in\{1,2\}$, has child types given by the downcrossings before the $i$th parent departure. Because the third and fourth stack entries are parent departures, there are at most two nonzero children of types one or two. Their mean matrix $B=2P_1$ is strictly positive with Perron radius one. The event that the first two choices take distinct children has probability $c_*=p_*p_2(b-1)/b>0$, and produces two children both of type one.

Let $u_h(i)$ be survival probability to generation $h$ from type $i$, and $a_h=w^Tu_h$, where the positive left Perron vector $w$ has sum one. For a fixed child of type-one parent, $(P_1)_{1j}>0$ is its probability of type $j$; monotonicity of survival in $h$ gives $u_h(1)\ge c_0\max_j u_h(j)\ge c_0a_h$ for $c_0=\min_j(P_1)_{1j}$. Conditional on offspring types the distinct descendant trees are independent, even though child types need not themselves be independent. The union formula for survival to generation $h+1$ gives $$u_{h+1}(i)=(Bu_h)_i-
 \mathbb E_i[\mathbf 1_{\{\text{two children}\}}u_h(\text{type A})u_h(\text{type B})].$$ The two-distinct-children event contributes at least $c_*u_h(1)^2$. Multiplying by $w$ yields $a_{h+1}\le a_h-ca_h^2$ for some $c>0$, implying $a_h\le(1+ch)^{-1}$ by reciprocals (if zero, it remains zero). If $H$ is the maximum generation visited in a complete fresh excursion, then $$\mathbb P(H\ge h)=u_h(1)\le C/(h+1).$$ This is the classical survival order, verified directly for the source's offspring process.

At $\mathcal C^+_0$, the bounded trial has $R_L=\min(R,L)$, $H_L\le\min(H,L)$. Summing tail probabilities and using (2) shows $$\mathbb E_{\mathcal C^+_0}R_L\ge c\sqrt L,\qquad
 \mathbb E_{\mathcal C^+_0}(1+H_L)=O(\log(2+L)).$$ For fixed $L$, apply (1) at the positive perturbations $\mathcal C^+_\epsilon$ and pass to $\epsilon\downarrow0$ using finite-horizon continuity. Then $$\limsup_{\epsilon\downarrow0}v(\mathcal C^+_\epsilon)
 \le \frac{\mathbb E_{\mathcal C^+_0}(1+H_L)}
 {\mathbb E_{\mathcal C^+_0}R_L}.$$ Now let $L\to\infty$. The ratio tends to zero, proving $v(\mathcal C^+_\epsilon)\to0$. This ordered argument uses the actual positive speeds from the original Theorem 1.3, not any speed existence claim for arbitrary zero-cookie environments.

# 4. A uniform lower bound for weak cookies {#a-uniform-lower-bound-for-weak-cookies .unnumbered}

We prove a deterministic counting lemma for general $b,M$. At a departure call the present vertex mature if its first $M$ cookie departures have already occurred. A target child is mature if its $M$ cookie departures already occurred prior to the arrival. Count up to the first $n$ departures:

-   $D_0$: downward cookie departures; $U_0$: upward cookie departures;

-   $D_s$: mature-origin downward departures to a mature child;

-   $W$: mature-origin downward departures to an immature child;

-   $U_1$: mature upward departures.

Down means toward a child and up toward the parent; root self-loops are counted as upward outcomes. Let $m=D_s+W+U_1$ be the number of mature departures, so $n-m=D_0+U_0$. Let $A$ be the number of distinct vertices with at least one mature departure by time $n$. We claim $$\tag{3}
 A\le D_s+2D_0+1,\qquad W\le bMA,\qquad U_0\le W+2D_0+M.$$

For the first inequality, at each nonroot vertex's first mature departure, its preceding incoming step either came from its parent or its child. In the parent case the target is already mature, so the incoming step is $D_s$ or $D_0$, and these charges are distinct across targets. In the child case the corresponding earlier departure from that vertex to its child must have used a cookie, before its first mature departure; charge to that $D_0$ step. These charges are distinct across origins. A single $D_0$ can be charged once as an incoming step and once as an earlier departure, hence at most twice. Add one for the root. It is important to count vertices having a mature departure, not all exhausted vertices, and no connectedness of this set is assumed.

For the second inequality, each of the $A$ mature-origin vertices has $b$ children, each receiving at most $M$ arrivals while immature: distinct such arrivals must have strictly increasing already-used departure counts in $\{0,\ldots,M-1\}$. This is valid even for the last arrival at time $n$, whose subsequent departure need not be included in the prefix.

For the third inequality, every cookie-upward departure from a nonroot vertex is preceded by an incoming step from its parent or child. In the parent case the target is still immature, so charge to that incoming $W$ or $D_0$ step. In the child case the previous departure from the vertex toward that child was also a cookie-down departure, since a cookie remains at the current visit. Charge to that $D_0$ step. The tree's unique path guarantees that each child return is paired with the preceding departure from that vertex and that charges to previous departures are distinct. Each $D_0$ step is charged at most once in each category, each $W$ at most once. There are additionally at most $M$ upward cookie self-loops at the root. This proves (3).

The height equals $D_0+D_s+W-U_0-U_1$ plus the number of root self-loops, so (3) yields $$\tag{4}
 |X_n|\ge D_s-U_1-D_0-M,\qquad n-m\le W+3D_0+M.$$ Assume that all $p_i\le\epsilon$. The centered outcome counts minus their predictable conditional means are martingales with bounded increments. By Azuma--Hoeffding and Borel--Cantelli each centered count is $o(n)$ almost surely. In particular $$D_s+W=qm+o(n),\quad U_1=(1-q)m+o(n),\quad D_0\le\epsilon n+o(n).$$ Equation (4) gives $$\liminf_n m/n\ge (1-3\epsilon)/(1+q).$$ Also $W\le bM(D_s+2D_0+1)$, hence $$(1+bM)D_s\ge qm-2bMD_0-bM+o(n).$$ Substitute into (4). If $q>(1+bM)/(2+bM)$, the resulting coefficient of $m$ is positive, so $$\begin{aligned}
 \liminf_n |X_n|/n\ \ge\
 &\left[\frac q{1+bM}-(1-q)\right]\frac{1-3\epsilon}{1+q}\\[-2mm]
 &-\left[1+\frac{2bM}{1+bM}\right]\epsilon.
\end{aligned}$$ This bound requires neither a speed limit nor a separate law of large numbers for digging walks. For $b=2,M=4,q=.99$ and $0<\epsilon\le10^{-3}$, its right side is at least $$\frac{997}{19900}-\frac{25}{9000}>\frac1{25}.$$ It applies to $\mathcal C^-_\epsilon$ and, by the original positive-cookie speed theorem, to its actual limiting speed.

# 5. Conclusion {#conclusion .unnumbered}

Take sufficiently small $\epsilon>0$. Every coordinate of $\mathcal C^-_\epsilon$ is strictly below the corresponding cookie in $\mathcal C^+_\epsilon$ (with common terminal bias). The original theorems establish transience and strictly positive limiting speeds for both. Section 3 gives $v(\mathcal C^+_\epsilon)<1/25$, and Section 4 gives $v(\mathcal C^-_\epsilon)>1/25$. This proves the conjectured failure of nondecreasing speed. $\square$

The result addresses the general multi-cookie conjecture, not the numerical two-cookie slice in Figure 1. No sharp speed formula, explicit best positive perturbation, or general velocity-continuity result is asserted. The critical branching ingredients are credited to the original paper; the new mechanism consists of the finite-trial height/duration bound and mature-cookie charging argument. Exact original wording and 2008 v3 chronology, current literature and major public solution catalogues were checked; no matching prior resolution was recovered, without claiming exhaustive firstness.

# AI Usage {#ai-usage .unnumbered}

Research led by OpenAI Dot. An AI research agent developed the independent finite fresh-trial ratio, critical perturbation argument and uniform pathwise counting lower bound, then checked the exact source's theorem hypotheses. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot mathematical reviewer checked the critical polynomial, finite-horizon iid trial construction, ordered continuity argument, mature-origin and target charging inequalities, root/prefix details, bounded-martingale limits, explicit constants and actual positive-speed scope. No human or Lean verification claimed.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
