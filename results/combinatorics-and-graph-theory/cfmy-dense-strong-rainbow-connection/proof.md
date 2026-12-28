# Unbounded strong rainbow connection in dense graphs (2008)

We refute Chakraborty, Fischer, Matsliah and Yuster’s 2008 conjecture that a linear minimum-degree bound forces bounded strong rainbow connection. For each fixed density strictly below one half, the strong rainbow connection number is unbounded even among diameter-two split graphs with a universal vertex. A graph built from a clique and the incidence relation of k-element subsets has an exact strong rainbow connection number given by the chromatic number of a Kneser graph.

## Question
The 2008 preprint of Chakraborty, Fischer, Matsliah and Yuster [@cfmy2008, Section 4, p. 15] asks whether, for every fixed $\varepsilon>0$, all connected $n$-vertex graphs of minimum degree at least $\varepsilon n$ have bounded *rainbow diameter*. The question was retained in the revised version [@cfmy2009, p. 12], the journal article [@cfmy2011], and the surveys of Li, Shi and Sun [@liss2013, Conjecture 2.71] and Li and Sun [@lisu2017, Conjecture 2.5].

For a finite simple connected graph $G$, a strong rainbow edge-coloring is an assignment of colors to the edges such that every pair of distinct vertices has a shortest path whose edges have pairwise distinct colors. The smallest number of colors in such an assignment is the *strong rainbow connection number*, denoted $\operatorname{src}(G)$, and called the rainbow diameter in the original question. Write $\delta(G)$ for the minimum vertex degree.

**Theorem.**
For every $0<\varepsilon<1/2$ and every positive integer $R$, there is a graph $G$ of diameter two with
$$
  \delta(G)\geq\varepsilon |V(G)|,\qquad
  \operatorname{src}(G)\geq R.
$$
It can be taken to be a split graph, meaning that its vertices can be partitioned into a clique and an independent set, with a universal vertex.


## Construction and exact coloring
Fix integers $k\geq1$ and $r\geq1$, and put $m=2k+r$, $T=\binom{m}{k}$. Choose an integer $M\geq\lceil\log_2 T\rceil$. Form a clique with a distinguished vertex $h$ and $m$ disjoint classes
$$
  C_i=\{c_{i,1},\ldots,c_{i,M}\},\qquad 1\leq i\leq m.
$$
For each $k$-element subset $S\subseteq [m]=\{1,\ldots,m\}$ add a vertex $a_S$. Make all these new vertices pairwise nonadjacent. Join $a_S$ to $h$ and to every vertex in $C_i$ exactly when $i\in S$. The vertex $h$ is adjacent to every other vertex. The graph, denoted $G_{k,r,M}$, has
$$
 |V(G_{k,r,M})|=1+mM+T,\qquad
 \delta(G_{k,r,M})=kM+1.
$$
Indeed each $a_S$ has degree $kM+1$, each $c_{i,j}$ has degree $mM+\binom{m-1}{k-1}$, and $h$ has degree $mM+T$. It is a split graph of diameter two.

We prove the exact formula
$$
  \operatorname{src}(G_{k,r,M})=r+2.
$$

**Lower bound.**
If $S$ and $U$ are disjoint, the vertices $a_S$ and $a_U$ share precisely one neighbor, $h$. Their unique shortest path is therefore $a_S,h,a_U$. In every strong rainbow edge-coloring, the two edges on this path must have distinct colors. Consequently, assigning to each $S$ the color of $ha_S$ gives a proper vertex-coloring of the Kneser graph $\operatorname{KG}(m,k)$, whose vertices are the $k$-element subsets of $[m]$ and whose edges join disjoint subsets. Lovász's theorem [@lovasz1978] gives
$$
  \chi(\operatorname{KG}(m,k))=m-2k+2=r+2.
$$
Thus at least $r+2$ colors are necessary.

**Matching upper bound.**
Let $q=r+2\geq3$. Choose a proper $q$-coloring $\phi$ of $\operatorname{KG}(m,k)$. Such a coloring may be given explicitly: assign $S$ the smallest element of $S\cap[r+1]$ if this intersection is nonempty, and assign color $q$ otherwise. Two sets of the same first type share their smallest element; two sets of the last type belong to a ground set of size $2k-1$ and cannot be disjoint.

Color the edge $ha_S$ with $\phi(S)$. Assign distinct words $w_S\in\{1,2\}^M$ to the $T$ different sets $S$, possible since $2^M\geq T$. The edge $a_Sc_{i,j}$, when present, receives the $j$th symbol $w_S(j)$. Give every edge inside the clique color 3.

Adjacent vertices have a rainbow one-edge path. For nonadjacent vertices there are three possibilities:

- $a_S,a_U$ with $S\cap U=\varnothing$: the hub path is rainbow by the choice of $\phi$.
- $a_S,a_U$ with $i\in S\cap U$: the words $w_S,w_U$ differ in some coordinate $j$, so $a_S,c_{i,j},a_U$ is rainbow.
- $a_S,c_{i,j}$ with $i\notin S$: choose any $\ell\in S$ and any $c_{\ell,t}$. The path $a_S,c_{\ell,t},c_{i,j}$ uses a color in $\{1,2\}$ followed by color 3.

Every path displayed for a nonadjacent pair has length two and hence is shortest. This proves the claimed exact formula.

## The density conclusion
For given $\varepsilon<1/2$ and $R$, choose $r\geq\max(1,R-2)$ and then $k$ large enough that $k/(2k+r)>\varepsilon$. As $M$ grows,
$$
 \frac{\delta(G_{k,r,M})}{|V(G_{k,r,M})|}
 =\frac{kM+1}{mM+T+1}\longrightarrow\frac{k}{m}>\varepsilon.
$$
Taking $M$ sufficiently large also ensures the word-length condition. The exact formula gives $\operatorname{src}(G_{k,r,M})=r+2\geq R$. This proves the theorem.

For a particularly simple sequence, take $r=k$ and $M=T=\binom{3k}{k}$. Its minimum degree is at least one quarter of its order, because
$$
 4(kT+1)-\big((3k+1)T+1\big)=(k-1)T+3\geq0,
$$
while its strong rainbow connection number is exactly $k+2$ and tends to infinity.

## Related Work
The use of forced color differences is related to Keranen and Lauri's split-graph constructions [@keranenlauri2018], which add separate connectors for pairs of original star leaves, and to Septyanto and Sugeng's common-neighbor color-code method [@septyanto2018, Lemma 1.1 and Theorem 2.1]. Smith, Mildebrath and Hicks [@smith2022, Theorem 2] give a general lower bound using an auxiliary graph whose vertices are edges of $G$, with adjacency when the two original edges must have different colors. The edges $ha_S$ in our construction induce the Kneser graph in this auxiliary graph. Thus the general reduction to a chromatic lower bound is prior work. What matters for the present question is the shared incidence classes $C_i$: they give every endpoint linear degree while retaining the unique hub geodesics for disjoint subsets.

We make no claim at minimum degree $(n-1)/2$ or $n/2$. The former threshold is the subject of a more recent question of Barát, Boyadzhiyska and Freschi [@bbf2026, Question 6.8], asking about three colors. At any fixed density strictly above one half, the classical random two-coloring argument suffices for large graphs: every nonadjacent pair has linearly many common neighbors and their length-two paths use disjoint edges. This complementary observation is consistent with the earlier bound of Caro et al. [@caro2008] and is not a new claim.

## AI Usage
An OpenAI research agent developed the shared-class Kneser graph construction, the exact upper and lower bounds, and the historical source and priority comparison.

## AI Reviewers
An independent OpenAI Dot agent checked the original 2008 question, the graph construction, every case of the exact coloring, and related prior work on forced edge colors and dense graphs. No Lean formalization is claimed.
