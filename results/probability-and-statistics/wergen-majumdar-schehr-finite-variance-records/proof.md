# Question and related work

Let $K$ walks start at zero and take independent, identically distributed symmetric atomless jumps of variance $\sigma^2\in(0,\infty)$. Write $M_i(j)$ for the maximum of walk $i$ through step $j$, including its start, $Y(j)=\max_i M_i(j)$, and $R(j)$ for the number of strict increases of $Y$ through step $j$. Counting the origin adds one. Wergen, Majumdar and Schehr (Wergen, Majumdar, and Schehr 2012, eqs. (58)–(62)) state:

> *Although we have not found a rigorous proof of the above result (59)*

Their equation (59) identifies the limiting record law with the maximum of $K$ independent Brownian running maxima (diffusion coefficient one). They gave the one-walk distribution, a lattice comparison, the mean asymptotics and numerical evidence; the single-walk record law is due to Majumdar and Ziff (Majumdar and Ziff 2008). Our argument is for every fixed $K$ and finite variance.



**Theorem 1**. *As $n\to\infty$, $$\max_{0\le j\le n}\frac{|R(j)-\sqrt2\,Y(j)/\sigma|}{\sqrt n}
 \longrightarrow 0\quad\text{in probability}.$$ Thus $R(\lfloor nt\rfloor)/\sqrt n$ converges in law on $[0,1]$ to $\sqrt2\max_{i\le K}\sup_{s\le t}B_i(s)$ for independent standard Brownian motions. In particular its terminal distribution function converges at $x\ge0$ to $\operatorname{erf}(x/2)^K$.*





*Proof.* *Individual record measures.* For one walk let $A(j)$ count its strict records and let $H_l$ be the successive ascending ladder-height increments. Centering and nondegeneracy give oscillation, and the strong Markov property gives iid positive $H_l$ with $M(j)=\sum_{l\le A(j)}H_l$. Donsker’s principle yields $M(n)/\sqrt n\Rightarrow\sigma|N(0,1)|$. On the other hand $A(n)/\sqrt n\Rightarrow|N(0,2)|$ by (Majumdar and Ziff 2008). Indeed, by Sparre Andersen the first strict ascending ladder time $T$ has $\mathbb P(T>j)=4^{-j}\binom{2j}{j}$, so $1-\mathbb E z^T=\sqrt{1-z}$. For $k\sim x\sqrt n$, the sum of $k$ iid ladder durations divided by $n$ has limiting Laplace transform $e^{-x\sqrt s}$ and limiting probability $\operatorname{erfc}(x/2)$ of being at most one.

If $\mathbb E H_1$ were infinite, the ladder-height averages would tend to infinity by truncation, forcing $A(n)/\sqrt n\to0$ in probability by tightness of $M(n)/\sqrt n$. The strong law and the two marginal limits therefore give $\mathbb E H_1=\sigma/\sqrt2$. Uniformly for $j\le n$, $M(j)-(\sigma/\sqrt2)A(j)=o_{\mathbb P}(\sqrt n)$: the largest absolute centered partial sum through $A(n)$ is $o(A(n))$ almost surely, and $A(n)/\sqrt n$ is tight. Jointly the scaled individual paths $(M_i/(\sigma\sqrt n),A_i/\sqrt n)$ converge to $(m_i,\sqrt2 m_i)$, $m_i(t)=\sup_{s\le t}B_i(s)$.

*Gluing along the leader.* Take a Skorokhod representation with almost sure uniform convergence, since all limits are continuous. Let $\nu_i^n=d(A_i/\sqrt n)$ and $\nu^n=d(R/\sqrt n)$ on scaled time. This construction loses no information: $R$ counts the positive jumps of $\max_i M_i$. Then $0\le\nu^n\le\sum_i\nu_i^n$, so every subsequence admits a measure limit along a further subsequence, bounded by $\sqrt2\sum_i dm_i$. On the open set where $m_i$ strictly exceeds all other maxima, the limit equals $\sqrt2 dm_i$: every compact subinterval has a positive gap, hence one and the same leader at its consecutive grid times for all sufficiently large $n$. A collective record there is exactly that walk’s record. Boundary grid cells disappear by atomlessness.

For $t>0$, $m_j(t)$ has an atomless half-normal distribution. Conditional on the entire path of $i$, Tonelli and independence show $\int \mathbf{1}_{m_i(t)=m_j(t)}\,dm_i(t)=0$ almost surely. The same holds for a tie between two others, by independence from $i$. There is no atom at zero. Thus every tie set is null for all individual limiting measures, and also for $d(\max_i m_i)\le\sum_i dm_i$. The unique possible limit is consequently $\sqrt2\,d(\max_i m_i)$, including at ties. The cumulative functions converge uniformly to the continuous limiting maximum. The scaled difference on the original space converges in law, hence in probability, to the zero path. Reflection of Brownian motion gives the stated distribution. ◻



#### Taking many walks afterwards.

Put $K\operatorname{erfc}(b_K/2)=1$ for $K>1$. The successive limit ($n\to\infty$ first, then $K\to\infty$) of $(R(n)/\sqrt n-b_K)/(2/b_K)$ is standard Gumbel, by the Gaussian tail ratio. The leading centering $2\sqrt{\log K}$ alone is insufficient on the fluctuation scale: with $L=\log K$, $b_K=2\sqrt L-(\log L+\log\pi)/(2\sqrt L)+o(1/\sqrt L)$. No uniformity for simultaneous growth or infinite-variance claim follows from this argument.

# AI Usage

OpenAI Dot developed the ladder-measure argument, proved the tie-set estimate, checked the limiting normalization and drafted the note.

# AI Reviewers

A separate AI reasoning pass checked the exact original fixed-$K$ statement, measure domination, approximation on single-leader intervals, and the sequential extreme-value corollary. No human or formal verification is claimed.





Majumdar, Satya N., and Robert M. Ziff. 2008. “Universal Record Statistics of Random Walks and lévy Flights.” *Physical Review Letters* 101: 050601. <https://doi.org/10.1103/PhysRevLett.101.050601>.





Wergen, Gregor, Satya N. Majumdar, and Grégory Schehr. 2012. “Record Statistics for Multiple Random Walks.” *Physical Review E* 86: 011119. <https://doi.org/10.1103/PhysRevE.86.011119>.




