# Original question

For a connected induced subgraph $F$ of $G$, its *inner boundary* consists of vertices of $F$ with a neighbor outside $F$. A boundary is transient for a process on $F$ if the process started at some vertex of $F$ avoids the boundary with positive probability. Fix a spatially constant offspring law of mean $m$, and let $\rho_e(G,m)$ be the infimum of $\rho(F)$ over connected induced subgraphs whose inner boundary is transient for the branching random walk on $F$. Here $\rho(F)$ is the exponential return rate of simple random walk on $F$.

In the 2007 first version of *Strong recurrence for branching Markov chains*, Müller (Müller 2007, sec. 5, Question 5.4, p. 26) asks whether the infimum is unchanged when the boundary need only be

> transient with respect to the SRW on $F$.

The question is not repeated in the 2008 published outlook (Müller 2008, sec. 3.4). It is distinct from the conjecture using finite boundaries and from the neighboring sufficiency conjecture using branching-transient boundaries.



**Theorem 1**. *There is a connected simple graph $G$ of maximum degree four such that, for the spatially constant offspring law with probabilities $p_1=19/20$ and $p_2=1/20$, the branching-transient-boundary infimum is $1$, while the simple-walk-transient-boundary infimum is at most $2\sqrt2/3<1$.*



# Sparse points simple walk can avoid

Start with the three-regular tree $T$ rooted at $o$. Let $P$ be its simple-walk kernel and $s=2\sqrt2/3$. The bound $\|P\|_{\ell^2}\le s$ follows by orienting toward an end: if $B$ sums over the two children, $\|B\|\le\sqrt2$ by Cauchy–Schwarz and the unique parent property, and $P=(B+B^*)/3$. Thus $P^{2k}(v,v)\le s^{2k}$.

Independently mark each vertex $v$ with probability $\eta q^{d(o,v)}$, forming a set $A$, where $q=99/100$ and $\eta>0$ is small. For a simple walk from $o$, the conditional expectation of $q^{d(o,X_{n+1})}$ given $X_n$ is at most $a(q)q^{d(o,X_n)}$, with $a(q)=(2q+q^{-1})/3<1$. Away from $o$ the radial move goes out with probability $2/3$; at $o$ the factor is $q\le a(q)$. The expected number of marked visits in the joint law is therefore at most $\eta/(1-a(q))$. Choose $\eta=(1-a(q))/4$. In particular there is a positive-measure set of realizations of $A$ that the walk from $o$ can avoid with positive probability.

# The same points cannot be avoided by branching walk

Write $Z_n$ for total generation size of the base-tree branching walk, $M_n(v)$ for its population at $v$, and $V_n$ for its set of distinct positions. To bound $L_n=\sum_v M_n(v)^2$, count ordered particle pairs according to their most recent common ancestor. The diagonal contributes $m^n$, with $m=21/20$. For an ancestor at $y$ in generation $j<n$, the expected contribution from pairs through distinct children is $$a_2 m^{2(n-j-1)}
 \sum_v P^{n-j}(y,v)^2
 =a_2 m^{2(n-j-1)}P^{2(n-j)}(y,y),
 \qquad a_2=\mathbb E[N(N-1)].$$ Here each child contributes a first-moment walk profile, and two children evolve independently. Since the expected number of such ancestors is $m^j$, substitution of $k=n-j$ gives $$\mathbb E L_n\le m^n\left(1+\frac{a_2}{m^2}
                   \sum_{k\ge1}(m s^2)^k\right)\le C m^n .$$ This holds for every starting vertex. Markov’s inequality and Borel–Cantelli give $L_n\le m^{3n/2}$ eventually almost surely. Also $Z_n/m^n\to W>0$ almost surely. Indeed, the bounded offspring law gives an $L^2$-bounded population martingale by the conditional variance recursion. Its limit has mean one, and the branching decomposition gives $\Pr(W=0)=p_1\Pr(W=0)+p_2\Pr(W=0)^2$, whence $\Pr(W=0)=0$. Cauchy–Schwarz now gives $$|V_n|\ge Z_n^2/L_n\ge c(\omega)m^{n/2}
 \quad\text{for all sufficiently large }n.$$

Conditional on such a branching path from $x$, the probability the independent marks miss $V_n$ is at most $$\exp\bigl(-\eta q^{n+d(o,x)}|V_n|\bigr).$$ Since $q\sqrt m>1$, these probabilities are summable. Conditional Borel–Cantelli and Fubini, then a countable intersection over $x$, show that for almost every deterministic mark set $A$ the branching walk from every vertex meets $A$ in all sufficiently late generations. Such a set $A$ is infinite: expected total visits to any given vertex by the base branching walk are finite, bounded by $\sum_n(ms)^n$ since $ms<1$. Fix one such $A$ that is also avoidable by simple walk from $o$.

# Attaching traps makes the full walk strongly recurrent

At every $v\in A$ attach a pendant path of $L+d(o,v)+1$ vertices by its near endpoint. Choose $L$ so that $m\cos(\pi/(L+1))>1$. The first $L$ vertices of each path have degree two in $G$. On them, the kernel killed at either end has top eigenvalue $\cos(\pi/(L+1))$. Restrict to descendants returning to the first vertex every $k$ generations without leaving these $L$ vertices, with $k$ chosen even and large enough that their mean number exceeds one. This produces a supercritical embedded Galton–Watson process with a fixed positive survival probability $b$, independent of the anchor. A particle at $v$ can start it along its first child’s very next step with probability $1/4$.

Survival of this embedded process implies infinitely many visits to every fixed $y$ in $G$: there are particles at the first path vertex at arbitrarily late sampled times, and at selected times spaced by more than the length of a fixed path to $y$, a first-child lineage has a fixed positive chance of following that path. The conditional failure product rules out infinitely many eligible trials with finitely many successes. This argument does not condition on survival in the estimate of individual trials.

From every unmarked vertex on the skeleton, the augmented walk agrees with the original branching walk until first contact with an anchor, hence reaches some anchor almost surely. From inside a pendant path, one first-child lineage reaches the attaching anchor almost surely by finite-path absorption. From an anchor one can start the seed immediately. Thus conditionally on the entire history to any generation, the probability of infinitely many visits to a given $y$ is at least $b/4$, by considering a surviving particle and its first future anchor. The conditional probability converges almost surely to the event’s indicator. The uniform lower bound therefore forces the indicator to be one. This holds from every start and for every target.

# The two infima

The original tree $T$ is an induced subgraph of $G$ with inner boundary precisely $A$. Its ordinary simple walk can avoid $A$, and $\rho(T)\le s$ by the norm bound. This gives the asserted upper bound for the simple-walk infimum.

By contrast, no proper connected induced $F\subsetneq G$ has transient boundary for its branching walk. If such a walk could avoid $\partial F$ with positive probability, it could be coupled with the walk on $G$ up to the first boundary visit, because all neighbors of a vertex in $F\setminus\partial F$ are already in $F$. With positive probability the latter walk would then never visit a vertex outside $F$, contradicting strong recurrence. Only $G$ itself is admissible on the branching side. Its spectral radius is one, since the finite killed kernels on the arbitrarily long paths have spectral radii tending to one. The two infima thus differ. Measuring the restriction’s radius using the killed kernel instead gives the same conclusion.

# Related work

Müller’s published example (Müller 2008, Example 3.19) uses attached rays on a tree of exploding degrees to obtain nonstrong recurrence. Here the original walk is *strongly* recurrent after finite decorations, and the key point is the contrast between the two kinds of boundary avoidance. Exponential trace growth of branching walks on homogeneous graphs is known (Benjamini and Müller 2012); the pair count above gives the generation-by-generation bound needed for the sparse marks. The [companion note](https://github.com/alexlegeartis/MathNotSlop/tree/main/results/probability-and-statistics/muller-strong-recurrence-sparse-traps) concerns the separate finite-boundary conjecture. We do not settle the adjacent conjecture using the branching-transient-boundary infimum.

# AI Usage

OpenAI Dot developed the coupling of an exponentially sparse random marking with two different walks and derived the generation-range second-moment bound. It then used uniform finite branching seeds and boundary coupling to separate the two spectral infima.

# AI Reviewers

An independent OpenAI review checked the exact first-version question, the range second moment and conditional Fubini argument, the uniform seed and martingale proof of strong recurrence, and the exclusion of proper branching-avoidable subgraphs.





Benjamini, Itai, and Sebastian Müller. 2012. “On the Trace of Branching Random Walks.” *Groups, Geometry, and Dynamics* 6 (2): 231–47. <https://ems.press/journals/ggd/articles/11173>.





Müller, Sebastian. 2007. “Strong Recurrence for Branching Markov Chains.” arXiv:0710.4651v1. <https://arxiv.org/abs/0710.4651v1>.





———. 2008. “Recurrence for Branching Markov Chains.” *Electronic Communications in Probability* 13: 576–605. <https://doi.org/10.1214/ECP.v13-1424>.




