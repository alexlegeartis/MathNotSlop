# Original question and answer

The distance matrix of independent uniformly sampled vertices describes a tree in the metric sampling topology. With no rescaling, a long dendron records such matrices using a base tree and a probability law on a point of the base and its nonnegative height. For different sample indices, the distance is the base distance plus the two heights; the diagonal is zero.

In Remark 10.8 of *Tree limits and limits of random trees*, Janson discusses the conditioned Galton–Watson example from his earlier survey (Janson 2012, Example 19.37). Along one subsequence it has two hubs of outdegree $n/3$, with no other macroscopic degrees. For this subsequence he conjectures that the limit

> “has a base consisting of a unit interval with the marginal distribution of $\nu$ concentrated on the two endpoints.” *Janson, Remark 10.8, [2020 preprint, p. 27](https://arxiv.org/pdf/2005.13832v1); [2021 journal, printed p. 873](https://doi.org/10.1017/S0963548321000055).*

The base really is an interval with endpoint sampling, but its length $L$ has law $\operatorname{Geom}(2/3)$ on $\{1,2,\ldots\}$. Given $L$, a sample chooses either endpoint with probability $1/2$ and an independent $\operatorname{Geom}(2/3)$ height. To see directly that no unit-interval endpoint law gives the same sampling limit, take four samples and subtract the smallest of the three complementary pair sums $D_{12}+D_{34}, D_{13}+D_{24},D_{14}+D_{23}$ from the largest, then divide by two. All the heights cancel. The result is $L$ when the endpoint split is $2+2$, and zero otherwise. Thus it exceeds one with probability $(3/8)(1/3)=1/8$, whereas for a unit interval it never does.

# A finite-hub limit theorem



**Theorem 1**. *Let $T_n$ be a uniform plane tree with a prescribed outdegree multiset, or conditionally uniform given a random such multiset. Suppose a fixed $h\ge2$ hubs have outdegrees $d_i$ with $d_i/n\to a_i>0$, and the largest other outdegree is $o(n)$. For random profiles these assumptions are in probability. Put $A=\sum_i a_i$, $b=1-A$, and $p_i=a_i/A$. The unscaled metric sampling limit is a random long dendron with the following law:*

1.  *The base topology is a tree $U$ on the hub labels with probability $\prod_i p_i^{\deg_U(i)-1}$.*

2.  *Its edge lengths are independent $\operatorname{Geom}(A)$, independent of $U$.*

3.  *Given this base, each sample chooses hub $i$ with probability $p_i$ and an independent $\operatorname{Geom}(A)$ height.*

*Here $\operatorname{Geom}(A)$ has mass $A b^{j-1}$ at $j\ge1$. In fact the actual reduced hub subtree converges in law to the base, and for each fixed sample size the conditional distance matrix law is asymptotically that of the dendron with this actual base.*



Label the vertices uniformly. Conditional on the indexed outdegrees $d_v$ and root $q$, the underlying unrooted tree is uniform with degrees $D_v=d_v+1-\mathbf1_{\{v=q\}}$: each such tree admits exactly $\prod_v d_v!$ child orderings. This also applies to a simply generated tree given its degree multiset. Put $N_v=D_v-1$, so $\sum_v N_v=n-2$. The root correction changes only one coordinate, by one.

#### Exact counting.

For a prescribed labeled tree $F$ with $s$ edges and at most $n-1$ vertices, put $f_v=\deg_F(v)$. Greenhill et al.’s forest formula (Greenhill et al. 2017, Lemma 3.2(i)) gives $$\label{eq:forest}
 \mathbb P(F\subseteq T_n\mid D)=
 \frac{(n-s-2)!}{(n-2)!}
 \left(\sum_{v\in F}N_v-s+1\right)
 \prod_{v\in F}(N_v)_{f_v-1},$$ where $(x)_j=x(x-1)\cdots(x-j+1)$, and incompatible degrees give probability zero. Indeed, contract $F$ to a vertex of degree $D'_F=\sum_{v\in F}(D_v-f_v)$. If $D'_F=0$ the extension is impossible. Otherwise count completions first by Prüfer words for the contracted tree and then by the $D'_F!/\prod_{v\in F}(D_v-f_v)!$ ways to redistribute its incident edges. Dividing by the Prüfer count for the original degree sequence yields <a href="#eq:forest" data-reference-type="eqref" data-reference="eq:forest">[eq:forest]</a>.

#### All reduced patterns.

For $r$ independent uniform samples, first discard the event of repetitions or sampling a hub, of probability $O((r^2+rh)/n)$. Fix the remaining sample labels and a pattern: a tree $U$ on the $h$ hubs, a positive integer length on each edge, and for each sample a pendant path of positive integer length from its chosen hub. Paths are internally disjoint and meet only at the specified hubs. Let $s$ be total length, $K=s-(h-1)-r$ the number of unmarked internal positions, and $m_i$ the number of sample pendants on hub $i$.

For each assignment of distinct ordinary vertices to the internal positions use <a href="#eq:forest" data-reference-type="eqref" data-reference="eq:forest">[eq:forest]</a>. Its prefactor is asymptotic to $n^{-s}$, its central sum is $(A+o(1))n$, and the product of hub factors is asymptotic to $$n^{h-2+r}\prod_i a_i^{\deg_U(i)+m_i-1}.$$ Sample endpoints contribute one. Each ordinary internal position contributes its $N_v$. Summing those products over distinct eligible labels gives $n^K(b^K+o(1))$: their total available $N_v$ is $bn+o(n)$, and the non-distinct terms are bounded, for $K\ge2$, by $\binom K2(\max_{\mathrm{ordinary}}N_v)(\sum_{\mathrm{ordinary}}N_v)^{K-1}
=o(n^K)$. The empty sum of products is interpreted as the single empty product when $K=0$. All estimates are uniform over the root and remaining sample labels, and valid in probability for random profiles. Different assignments realizing the same pattern are disjoint by uniqueness of the geodesics.

The probability of the pattern therefore tends to $$A b^K \prod_i a_i^{\deg_U(i)+m_i-1}.$$ This is exactly the product of the weighted Cayley mass, the $h-1$ geometric masses of the core edges, and the $r$ site/height probabilities $p_i A b^{j-1}$. Prüfer words give normalization of the topology probabilities. The pattern probabilities sum to one in the limit. Consequently no other type of reduced subtree contributes asymptotically, and convergence on the countable set of patterns (with an exception state) holds in total variation. The case $r=0$ gives the claimed core law.

#### Conditional laws.

Write $S_n$ for the actual reduced hub base, with an exception state for other topologies. For a fixed valid $r$-sample attachment record $u$, let $Q_n(u)$ be its probability conditional on $T_n$ with hubs marked. Let $q(u)$ be its product mass in the limit, and $\pi_s$ the limiting mass of base $s$. The pattern limit gives $$\mathbb E[\mathbf1_{\{S_n=s\}}Q_n(u)]\longrightarrow\pi_s q(u).$$ Using two independent groups of $r$ samples conditional on $T_n$ also gives the limit $\pi_s q(u)^2$ for $\mathbb E[\mathbf1_{\{S_n=s\}}Q_n(u)^2]$: the joint $2r$-sample pattern is valid with probability tending to one. Thus $\mathbb E[\mathbf1_{\{S_n=s\}}(Q_n(u)-q(u))^2]\to0$ for each fixed $s,u$. Truncation to finite sets of $s,u$ with arbitrarily high limiting mass upgrades this to total variation convergence of the conditional attachment law in probability. The invalid probability tends to zero, and valid records determine the distance matrix from the base. This proves the same comparison for the conditional distance matrices. Applying it for each $r$, and using the product metric on the sequence of sampling laws, proves Theorem <a href="#thm:main" data-reference-type="ref" data-reference="thm:main">1</a>.

# The two subsequences in Janson’s example

The degree support in Example 19.37 is a sparse sequence $(k_j)$ satisfying $k_j>j k_{j-1}$. At $n=3k_j$, with probability tending to one there are exactly two outdegrees $k_j$; every other one is at most $k_{j-1}$, since $\sum_v d_v=3k_j-1$ and $k_{j+1}>3k_j$ for large $j$. Here $a_1=a_2=1/3$, giving the limit stated above. The parameter $A=2/3$ is determined by the two hub degrees; it is not one minus the original offspring mean.

On the other subsequence $n=k_j$, the maximum outdegree is at most $k_{j-1}=o(n)$. For fixed $\ell\ge1$, sum <a href="#eq:forest" data-reference-type="eqref" data-reference="eq:forest">[eq:forest]</a> over all paths of length $\ell$ joining two given distinct vertices. The central sum is at most $(\ell+1)\max_v N_v$; the ordinary internal products sum to at most $(n-2)^{\ell-1}$, and the prefactor is $O_\ell(n^{-\ell})$. Thus the probability of distance $\ell$ is $O_\ell(\max_v N_v/n)$, uniformly over the two labels. The two-sample distance tends to infinity in probability, so this subsequence has no unscaled sampling limit. No rescaled limit is asserted.

# Related work

Janson’s Theorem 10.1 treats the single-hub regime; Stufler’s rerooting results concern local limits (Janson 2021; Stufler 2018). The weighted tree law and reduced subtrees for $p$-trees are classical (Camarri and Pitman 2000). The finite-tree enumeration used here is already in Greenhill et al. (Greenhill et al. 2017). The contribution is the finite-macroscopic-degree unscaled limit, including its random conditional sampling laws and the explicit answer for the original sparse example.

# AI Usage

OpenAI Dot derived the limit by summing a prescribed-degree subtree count over internally disjoint paths and using repeated samples to pass from averaged to conditional sampling laws. No simulations or Lean formalization were used.

# AI Reviewers

An independent OpenAI research agent checked the original subsequences and degree support, the Prüfer count and path-pattern normalization, the conditional second moment, and the four-sample test excluding a unit interval.





Camarri, Michael, and Jim Pitman. 2000. “Limit Distributions and Random Trees Derived from the Birthday Problem with Unequal Probabilities.” *Electronic Journal of Probability* 5 (2): 1–18. <https://doi.org/10.1214/EJP.v5-58>.





Greenhill, Catherine, Mikhail Isaev, Matthew Kwan, and Brendan D. McKay. 2017. “The Average Number of Spanning Trees in Sparse Graphs with Given Degrees.” *European Journal of Combinatorics* 63: 6–25. <https://doi.org/10.1016/j.ejc.2017.02.003>.





Janson, Svante. 2012. “Simply Generated Trees, Conditioned Galton–Watson Trees, Random Allocations and Condensation.” *Probability Surveys* 9: 103–252. <https://doi.org/10.1214/11-PS188>.





———. 2021. “Tree Limits and Limits of Random Trees.” *Combinatorics, Probability and Computing* 30 (6): 849–93. <https://doi.org/10.1017/S0963548321000055>.





Stufler, Benedikt. 2018. “Local Limits of Large Galton–Watson Trees Rerooted at a Random Vertex.” In *29th International Conference on Probabilistic, Combinatorial and Asymptotic Methods for the Analysis of Algorithms*, 110:34:1–11. LIPIcs. <https://doi.org/10.4230/LIPIcs.AofA.2018.34>.




