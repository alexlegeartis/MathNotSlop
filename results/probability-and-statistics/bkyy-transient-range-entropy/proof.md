# Original question

Benjamini, Kozma, Yadin and Yehudayoff (Benjamini et al. 2010), Section 3.3, p. 1091 (preprint dated March 18, 2009), ask about the entropy $H(n)$ of the labelled vertex set visited by simple random walk on an infinite transient graph. They give a tree with entropy $O(\log^2 n)$ and ask:

> “Is it possible to get a smaller entropy?” *Benjamini, Kozma, Yadin and Yehudayoff (2009/2010), Section 3.3.*



**Theorem 1**. *For every $\varepsilon>0$ there is a connected, locally finite, simple transient graph and a starting vertex for which $$H(R_n)=O(\log n(\log\log n)^{2+\varepsilon}),$$ where $R_n$ is the set of vertices visited by time $n$. In particular $H(R_n)=o(\log^2 n)$.*





*Proof.* Fix $\varepsilon>0$. Put $c_j=\lceil(j+2)(\log(j+2))^{1+\varepsilon}\rceil$, $M_j=2^{j+J}$ for $j\ge0$, and $c_{-1}=0$. Choose the integer $J$ large enough that $c_{j-1}+c_j+1\le M_j$ for every $j$. Make disjoint cliques $C_j$ of sizes $M_j$, with consecutive cliques joined by a matching of size $c_j$. Incoming and outgoing ports are disjoint. Thus each degree in $C_j$ is $M_j-1$ or $M_j$. Start at a non-port in $C_0$. Send a unit flow evenly over each matching, and within $C_j$ send $1/(c_{j-1}c_j)$ from every incoming port to every outgoing port; the source distributes equally over the first matching. The energy is $$1/c_0+\sum_{j\ge0}1/c_j+\sum_{j\ge1}1/(c_{j-1}c_j)<\infty.$$ The finite-energy criterion (Lyons and Peres 2016) gives transience.

Let $\tau_j$ denote first entry into $C_j$, $J_n$ the largest visited index, and $K_{j,n}=M_j-|R_n\cap C_j|$. For $M\ge2$ set $$G_M(v)=M h_b(\min\{v/M,1/2\}),\quad
h_b(s)=-s\log s-(1-s)\log(1-s).$$ This is increasing and concave on $[0,M]$, and $G_M(0)=0$. For integer $v\ge1$ it bounds both $\log M$ and $\log\binom Mv$. Encode $J_n$, then one full-or-not bit for each visited clique, then missing counts and subsets only for partially visited cliques. The conditional entropy chain rule gives $$H(R_n)\le\log(n+1)+(1+\mathbb E J_n)\log2
 +2\sum_{j\ge0}E_j(n),
 \qquad
 E_j(n)=\mathbb E[\mathbf1_{\{\tau_j\le n\}}G_{M_j}(K_{j,n})].$$ There are only finitely many possible vertices at each deterministic time.

*A trace estimate.* Fix a clique $C$ of size $M$, start inside it, and stop on first reaching a target $A$ outside it, either the complement of $C$ or a later clique. Observe the successive visits to $C$, counting internal steps and excursions that return before hitting $A$; kill the trace on hitting $A$. In both cases the stopping time is almost surely finite (until the target is hit, the walk is in a finite connected set). Let $D_s$ indicate survival through $s$ trace transitions, $X_s$ be the current trace vertex, and $K_s$ the missing count. Each unvisited vertex is reached directly with probability at least $1/M$ at the next transition. Therefore $$\mathbb E[D_sK_s]\le M(1-1/M)^s,\qquad
 \mathbb E[D_s G_M(K_s)]\le G_M(M(1-1/M)^s).$$ The second inequality uses Jensen with missing count zero upon death. For $s\le M$ use $G_M\le M\log 2$, and for $s>M$ use $h_b(v)\le v(1+\log(1/v))$ for $v\le1/2$. Consequently $\sum_{s\ge0}\mathbb E[D_sG_M(K_s)]\le C M^2$, with a numerical constant $C$.

Write $p(x)$ for the probability of death on the next trace transition from $x$, and $S=\sum_{x\in C}p(x)$. Given an alive trace state, a direct move to any specified other vertex has probability at most $1/(M-1)$, and the total probability of an excursion to any vertex outside the clique is at most $1/(M-1)$ (at most one external neighbour). Hence the conditional expectation of $D_s p(X_s)$ given an alive history at $s-1$ is at most $2S/(M-1)$. Counts cannot increase on surviving transitions. At death the expected missing-set cost is thus $$\sum_{s\ge0}\mathbb E[D_sG_M(K_s)p(X_s)]\le C MS.$$ Here the initial term is at most $M\log2\,S$, and the remaining terms use the preceding summable estimate. All bounds are uniform over entry vertices.

For $C=C_j$ and first exit as the target, $S\le(c_{j-1}+c_j)/(M_j-1)$, so the cost is $O(c_{j-1}+c_j)$. For target $C_k$, $k>j$, the sum of $\deg(x)p(x)$ over $x\in C_j$ is the effective conductance between the two wired cliques by the Dirichlet current identity. The cutsets given by the consecutive matchings and the Nash–Williams bound (Lyons and Peres 2016) therefore give $$M_j S\le 2\left(\sum_{i=j}^{k-1}1/c_i\right)^{-1}.$$

*Early cliques.* Take $h=\lfloor\log_4 n\rfloor$, $L=\lceil4\log_2(h+2)\rceil$, $k=h-L$, $\ell=h+L$. We consider large $n$ so that $k\ge1$. The finite chain through $C_k$ has $O(M_k^2)$ edges and every earlier vertex is at graph distance at most $2k+1$ from a fixed vertex in $C_k$. The commute identity bounds the mean first hitting time of $C_k$, uniformly over earlier starts, by $CkM_k^2$. The walk killed at $C_k$ is unchanged by truncation. Markov’s inequality and the strong Markov property applied repeatedly in intervals of twice this bound show $$\mathbb P(\tau_k>n)\le 2^{-\lfloor n/(C' k M_k^2)\rfloor}
 \le \exp(-c h^7).$$ If $\tau_k\le n$, the missing count at time $n$ in any $C_j$, $j<k$, is at most the missing count when the trace from its first entry is killed on hitting $C_k$. If $\tau_k>n$, the total cost is bounded by $O(M_k)$. The estimate above and monotonicity of $c_i$ give $$\sum_{j<k}E_j(n)\le C\sum_{j<k}
 \left(\sum_{i=j}^{k-1}1/c_i\right)^{-1}+o(1)
 \le C c_k\sum_{r=1}^k 1/r+o(1).$$

*Late cliques.* Write $r_j=\mathbb P(\tau_j\le n)$ and $d_j=c_{j-1}/(M_{j-1}-1)^2$ for $j\ge1$. Upon first entry to $C_{j-1}$, the walk cannot immediately enter $C_j$ by disjointness of ports and the chosen initial vertex. At any first hit of $C_j$ at a specified later time, the preceding two steps necessarily start in $C_{j-1}$, select an outgoing port there and cross the matching. The conditional probability of these two steps is at most $d_j$. Strong Markov at $\tau_{j-1}$ and summation over its possible times yield $$\mathbb P(\tau_j=s)\le r_{j-1}d_j
 \quad (s\le n),\qquad
 r_j\le r_{j-1}\min(1,nd_j).$$ To bound $E_j(n)$: if the walk has exited $C_j$ at least once, use the first-exit estimate above after first entry, and monotonicity of missing counts. Its cost is at most $C(c_{j-1}+c_j)r_j$. If the walk has not yet exited, condition on its entry at time $s$. Its trace transitions until $n$ are internal steps. The first coupon estimate, summed over $s$ using the entry atom bound, gives cost at most $CM_j^2 d_j r_{j-1}\le Cc_{j-1}r_{j-1}$. Combining gives $$E_j(n)\le C(c_j+c_{j-1})r_{j-1}.$$ The $O(\log h)$ indices $k\le j<\ell$ incur total $O(c_h\log h)$. For $j\ge\ell$, $nd_j\le Cc_{j-1}4^{h+1-j}\le1/2$ for sufficiently large $n$: the initial bound tends to zero and subsequent ratios tend to $1/4$. Thus $r_{j-1}\le2^{-(j-\ell)}$ for $j\ge\ell$, $\sum_{j\ge\ell}E_j(n)=O(c_h)$, and $\mathbb E J_n=\sum_{j\ge1}r_j\le\ell+O(1)$. Inserting these estimates into the entropy bound yields $O(c_h\log h)$, the asserted rate. ◻



#### Scope.

Windisch (Windisch 2010) answered the separate question on vertex-transitive graphs before journal publication. The 2026 work of Benjamini and Salez (Benjamini and Salez 2026) treats expected range cardinality, rather than entropy. The present theorem answers the existence question, not the optimal possible rate; it makes no claim with bounded degrees or for trees alone.

# AI Usage

An OpenAI research agent derived the construction and entropy estimates, and prepared the proof.

# AI Reviewers

A separate OpenAI agent independently checked the original question, the finite-energy flow, killed trace estimates, and early- and late-clique entropy bounds, including the slowly varying matching sizes. No machine-checking is claimed.





Benjamini, Itai, Gady Kozma, Ariel Yadin, and Amir Yehudayoff. 2010. “Entropy of Random Walk Range.” *Ann. Inst. H. Poincaré Probab. Statist.* 46 (4): 1080–92. <https://doi.org/10.1214/09-AIHP345>.





Benjamini, Itai, and Justin Salez. 2026. “How Fast Does the Range of Simple Random Walk Grow?” <https://arxiv.org/abs/2602.11051>.





Lyons, Russell, and Yuval Peres. 2016. *Probability on Trees and Networks*. Cambridge University Press.





Windisch, David. 2010. “Entropy of Random Walk Range on Uniformly Transient and on Uniformly Recurrent Graphs.” *Electronic Journal of Probability* 15: 1143–60. <https://doi.org/10.1214/EJP.v15-787>.




