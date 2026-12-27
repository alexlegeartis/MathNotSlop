::: slopquestion
In the transient critical regime of Proposition 1.9, is the almost-sure liminf of $|X_n|/n$ equal to its actual limit?
:::

# 1. Statement and source ingredients {#statement-and-source-ingredients .unnumbered}

Consider the rooted $b$-ary tree, $b\ge2$, with the convention that the root is its own parent. At the $j$th visit to a vertex, the walk moves to a uniformly chosen child with total probability $p_j$ for $j\le4$, and with probability $q$ thereafter; otherwise it moves to the parent. Choices at different vertices and successive stack entries may be sampled independently. The parameters of Proposition 1.9 in [@basdevantsingh] are $${\cal C}=(p_1,p_2,0,0;q),\qquad q\ge b/(b+1),\quad q<1,\quad
 \rho(P_1)=1/b,$$ where $p_i\in[0,1)$ and $$P_1=\begin{pmatrix}
 p_1/b+p_1p_2/b-2p_1p_2/b^2 &p_1p_2/b^2\\
 (p_1+p_2)/b-2p_1p_2/b^2&p_1p_2/b^2
 \end{pmatrix}.$$ The question concerns the actual ratio $|X_n|/n$, where $|x|$ is generation.

**Theorem.** Under every hypothesis of Proposition 1.9, almost surely, $$|X_n|\longrightarrow\infty,\qquad
 |X_n|=O_\epsilon(n^{1/2+\epsilon})
 \quad\text{for every }\epsilon>0.$$ In particular $\lim_n |X_n|/n=0$.

The transience assertion is the source's theorem; the new assertion is the all-time upper bound and resulting zero limit. We use its exact branching representation and duration asymptotics. Define $S_0=0$ and $D_0$ as the time of the first self-loop at the root. Recursively let $S_i$ be the first arrival at a vertex never visited before after $D_{i-1}$, and $D_i$ the first return to its parent after $S_i$. Proposition 6.5 in [@basdevantsingh], the proof of Proposition 1.9, shows that these stopping times are finite almost surely and that each excursion corresponds to a critical two-type branching process. If its positive-type progeny tree has type-weighted population $\Lambda$, its duration is $R=D_i-S_i=2\Lambda-1$ and $$\label{eq:duration}
 \mathbb P(R>x)\sim c_R x^{-1/2},\qquad c_R>0.$$ This critical duration tail is prior, explicitly obtained in the source.

Let $H_i$ be the maximum generation visited during excursion $i$, relative to its fresh root. The excursion pairs $(R_i,H_i)$ are iid, not necessarily with independent coordinates. Indeed, each fresh vertex has an entirely unvisited descendant subtree. Conditional on the walk history at $S_i$, the stacks there are unexposed independent stacks with their original law. Until $D_i$ the walk does not leave that subtree except by the terminal return to the parent. Earlier excursion pairs are measurable at $S_i$. A later descendant subtree might be contained in an earlier subtree as an abstract set of vertices, but no stacks in it have yet been visited or exposed. Thus the relevant independence is deferred sampling of unused stacks, not disjointness of whole abstract subtrees. The root self-loop has exactly the same role as a terminal move to a parent in the first excursion. Transience and finiteness of each fresh excursion ensure there are infinitely many such trials.

# 2. A height tail for the critical offspring tree {#a-height-tail-for-the-critical-offspring-tree .unnumbered}

The spectral assumption forces $p_1,p_2>0$: if $p_1=0$ the spectral radius is zero, and if $p_2=0$ it is $p_1/b<1/b$. All entries of $P_1$ are positive. For types $i=1,2$ the successive choices at a vertex stop upon its $i$th parent departure. Because the third and fourth choices are forced parent departures, this stop occurs by the fourth choice, regardless of the initial two. A child's type is its number of downcrossings from the parent before the stop. There are at most two nonzero children, each of type one or two, and the mean offspring matrix is $M=bP_1$. Conditional on a parent's offspring types, descendant families of distinct offspring are independent. In particular we need not assume child types themselves are independent. The event that the first two choices select distinct children has probability $$c_*=p_1p_2(b-1)/b>0$$ for either parent type and produces two children both of type one.

Let $u_h(i)$ be the probability to survive to generation $h$ starting from one particle of type $i$. Thus $u_0(i)=1$ and $u_{h+1}(i)\le u_h(i)$. Take a strictly positive left Perron vector $v$ of $M$ with $v^TM=v^T$ and $\sum v_i=1$, and write $a_h=v^Tu_h$. For a fixed child of a type-one parent, its probability of type $j$ is $(P_1)_{1j}>0$. Therefore, with $c_0=\min_j(P_1)_{1j}>0$, $$u_h(1)\ge u_{h+1}(1)\ge c_0\max_j u_h(j)\ge c_0a_h.$$ The offspring union formula for survival, using at most two nonzero children and conditional independent descendant families, gives $$u_{h+1}(i)=(Mu_h)_i-
 \mathbb E_i\big[\mathbf 1_{\{\text{two children}\}}
 u_h(\text{type A})u_h(\text{type B})\big].$$ Using just the two-distinct-children event for a type-one parent yields $$a_{h+1}\le a_h-v_1c_*u_h(1)^2\le a_h-c_1 a_h^2,
 \qquad c_1=v_1c_*c_0^2>0.$$ Taking reciprocals while positive gives $1/a_{h+1}-1/a_h\ge c_1$; if $a_h$ ever vanishes, all further terms vanish. Hence $a_h\le(1+c_1h)^{-1}$. In particular the fresh excursion height satisfies $$\label{eq:height}
 \mathbb P(H_i\ge h)=u_h(1)\le C/(h+1).$$ The critical survival order in the height-tail bound is classical; this proof verifies it directly for the bounded two-type process here. Its use to control the entire-time depth, rather than a new branching survival theorem, is the relevant new ingredient.

# 3. Comparing accumulated heights and traversal times {#comparing-accumulated-heights-and-traversal-times .unnumbered}

Fix $0<\beta<1$. By the height-tail bound, $\mathbb E(1+H_i)^\beta<\infty$. Subadditivity of power $\beta$ and the iid strong law give $$\label{eq:hsum}
 \sum_{i=0}^k(1+H_i)
 \le\left(\sum_{i=0}^k(1+H_i)^\beta\right)^{1/\beta}
 =O(k^{1/\beta})\quad\text{a.s.}$$ For $0<\delta<1$, the lower tail estimate from the duration-tail asymptotic and independence across excursions give, for large $k$, $$\mathbb P\!\left(\max_{0\le i<k}R_i<k^{2-\delta}\right)
 \le \exp(-c k^{\delta/2}).$$ The bound is summable. Borel--Cantelli therefore gives $$\label{eq:rsum}
 \sum_{0\le i<k}R_i\ge k^{2-\delta}
 \quad\text{eventually a.s.}$$ Note that independence between $R_i$ and $H_i$ within an excursion was never used.

For every time $n$, take the index $k$ with $S_k\le n<S_{k+1}$. Between $D_i$ and the next $S_{i+1}$ no new vertices are found. Every new vertex during excursion $i$ is a descendant of its fresh root, which itself is a child of a previously visited vertex (except the initial tree root at generation zero). Thus attaching this new explored tree increases the greatest explored generation by at most $1+H_i$, whether or not its traversal has finished. Inductively, $$|X_n|\le \sum_{i=0}^k(1+H_i),
 \qquad
 n\ge S_k\ge \sum_{i<k}R_i.$$ These two deterministic inequalities hold even while traversing the already visited region after a long excursion. Counting its elapsed time can only strengthen the second inequality; such traversal does not increase the maximum explored depth.

Combining the accumulated-height bound and the duration lower bound yields, for large $n$ almost surely, $$|X_n|\le C_\beta k^{1/\beta}\le
 C_\beta n^{1/[\beta(2-\delta)]}.$$ Given $\epsilon>0$, choose $\beta\uparrow 1$ and $\delta\downarrow0$ so that $1/[\beta(2-\delta)]<1/2+\epsilon$. A countable sequence of rational $\epsilon\downarrow0$ makes the assertion simultaneous. Taking any $\epsilon<1/2$ proves zero limiting speed. $\square$

# 4. Scope {#scope .unnumbered}

The original proof forces a zero liminf using very long critical excursions. The improvement is a uniform over time estimate by their accumulated heights, whose tails are substantially lighter than their durations. We do not obtain a converse growth inequality, a sharp lower exponent, or a full scaling limit. This settles the specific limit question in Proposition 1.9, not generic velocity behavior of all cookie environments. The separate speed comparison conjecture after Theorem 1.3 is not part of this question.

The original 2008 version 3 and final 2009 question and proposition were checked directly. Targeted current literature, the main MathNotSlop catalogue and complete Left to Solve plus additional public research indices were checked for this exact question; no matching prior solution was recovered. This is not a claim of exhaustive historical novelty.

# AI Usage {#ai-usage .unnumbered}

Research led by OpenAI Dot. An AI research agent developed the critical height/time comparison and checked the exact original branching representation and source scope. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot mathematical reviewer checked the source excursion decomposition, two-type Perron recursion, independence under deferred sampling, all-time record-height bound and Borel--Cantelli duration lower estimate. No human or Lean verification claimed.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
