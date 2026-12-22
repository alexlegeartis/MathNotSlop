# Original question

Problem 12, posed by Roland Häggkvist in 1990 and published in (Bang-Jensen and Toft 1992, 354), asks:

> Does every graph on $4n$ vertices, each of degree at least $2n$, contain every $3$-regular bipartite graph on at most $4n$ vertices ($n$ large)?

Here containment means not necessarily induced. The editors also record an oral special case with only $2n$ vertices in the target. Our spanning counterexamples answer the printed question, not that shorter-target case.

# Related Work

A small separator already refutes the literal question: join each of two disjoint $(2n-1)$-cliques to both vertices of a $K_2$, and take the cubic bipartite prism $C_{2n}\mathbin{\square}K_2$ as target. The two joining vertices separate the host, whereas the prism is $3$-connected: two deletions in one cycle leave the other intact and a matching edge for each survivor, and one deletion in each leaves two paths and surviving matching edges. Our regular host instead has vertex connectivity equal to its degree. Abbasi (Abbasi 2000) used overlapping cliques in an obstruction relating bandwidth and degree slack. With any fixed positive slack above half the host order, the bandwidth theorem of Böttcher, Schacht, and Taraz (Böttcher, Schacht, and Taraz 2009) guarantees all bounded-degree bipartite spanning targets of sufficiently small linear bandwidth. Our examples are at exactly half, with bounded bandwidth and a maximally connected regular host. The fragment replacement used below is the standard cubic star product, reviewed in (Gutiérrez and Gómez 2026); the issue here is whether the sides of a matching cut have equal size, not the existence or maximum number of edges of a separating matching.



**Theorem 1**. *For every integer $t\ge1$, put $n=5t+3$. There is a $2n$-regular, $2n$-connected graph on $4n$ vertices having no spanning copy of a certain $3$-connected cubic bipartite graph of bandwidth at most $31$.*





*Proof.* The host is two $2n$-cliques linked by a perfect matching. Deleting fewer than $2n$ vertices leaves both cliques nonempty and a joining edge intact. The host is $2n$-regular, so its vertex connectivity is exactly $2n$. Any spanning subgraph inherits a *matching bisection*: two equally large classes with crossing edges a matching.

For the target let $k=2t+1$ and make a cubic graph $M$ by adding the antipodal edges $j(j+k)$ to the cycle on $\mathbb Z/(2k)$. It is bipartite because $k$ is odd. It is $3$-connected. Removing at most two vertices either leaves a connected cycle path (or the original cycle), or leaves two surviving intervals of the cycle. The shorter interval has at most $k-1$ vertices, so all their antipodes are outside it. With at least three vertices in the shorter interval, one of those antipodes survives and joins the two intervals. Otherwise every deleted bracketing vertex is at cycle distance at most two from each vertex of the shorter interval, so every antipode survives.

Replace one vertex of $M$ by a cube with one vertex removed, and every other vertex by $K_{2,3}$. In either fragment call its three degree-two vertices *ports*. Assign the three edges at each vertex of $M$ bijectively to the ports of its fragment, and join the corresponding ports along each edge of $M$. All ports of a fragment lie on one side of its bipartition. Give that side the color of the original vertex in a proper two-coloring of $M$, so the target is bipartite. It is also simple and cubic, and its order is $7+5(2k-1)=20t+12=4n$.

To show $3$-connectivity, first note that adding back a vertex adjacent to the three ports in either fragment gives a $3$-connected graph, the cube or $K_{3,3}$. This is immediate for $K_{3,3}$; for the cube use its two opposite square faces and the matching joining them, as for the prism above. Thus each fragment remains connected after at most one deletion, since this amounts to at most two deletions in its capped graph. If at most one vertex is deleted per fragment, at most two edges of $M$ are lost and its $3$-edge-connectivity connects the surviving fragments. If two deletions are in the same fragment, its every remaining component has a surviving port, since adding the cap yields a connected graph after those two deletions. All untouched fragments remain connected through $M$ with the damaged vertex removed; each surviving port in the damaged fragment attaches to them.

In any red–blue matching cut each vertex has at least two neighbors of its own color. In an ordinary $K_{2,3}$ fragment, the two vertices of degree three within the fragment cannot have opposite colors, as they would need two neighbors of each color among the same three ports. Each port shares their common color because it is adjacent to both. Thus this fragment contributes $0$ or $5$ red vertices.

In the cube fragment each vertex has at most one neighbor outside the fragment, and nonports have none. A nonempty color cannot occur just once, as that vertex would have at most one neighbor of its color. If a color occurred twice, the two vertices would have to be adjacent ports: they need each other as neighbors, and a nonport cannot have a second neighbor of the same color. The ports are independent, so this is impossible. Applying this to each color, the number of red vertices in the cube fragment is in $\{0,3,4,7\}$. It is never $1$ modulo $5$, but a matching bisection would have $2n=10t+6\equiv1\pmod5$ red vertices. This proves noncontainment.

Finally group the antipodal pairs of $M$ into columns with indices in $\mathbb Z/k$. Edges of $M$ lie within columns or between cyclically consecutive ones. The order $0,1,k-1,2,k-2,\ldots$ places cyclic neighbors within two positions of one another. List all target vertices in each column consecutively in that order. The column sizes are $10$, except one of size $12$, so the interval of any edge spans at most three columns with at most $32$ vertices in total. The bandwidth is at most $31$. ◻



# AI Usage

OpenAI Dot proposed the modular obstruction and the cube replacement, and checked the connectivity and bandwidth arguments against the exact published formulation.

# AI Reviewers

A separate OpenAI reviewer independently checked the printed and oral formulations, vertex connectivity, the modular matching-cut obstruction, the bandwidth bound, and the distinction from prior matching and bisection results.





Abbasi, Sarmad. 2000. “How Tight Is the Bollobás–Komlós Conjecture?” *Graphs and Combinatorics* 16 (2): 129–37.





Bang-Jensen, Jørgen, and Bjarne Toft. 1992. “Unsolved Problems Presented at the Julius Petersen Graph Theory Conference.” *Discrete Mathematics* 101 (1–3): 351–60. <https://doi.org/10.1016/0012-365X(92)90616-N>.





Böttcher, Julia, Mathias Schacht, and Anusch Taraz. 2009. “Proof of the Bandwidth Conjecture of Bollobás and Komlós.” *Mathematische Annalen* 343 (1): 175–205. <https://doi.org/10.1007/s00208-008-0268-6>.





Gutiérrez, Juan, and Renzo Gómez. 2026. “Separating Matchings in Cubic Graphs.” <https://arxiv.org/abs/2604.17226>.




