::: slopquestion
Does there exist a graph $G$ whose $\gamma$-graph sequence is a cycle of length greater than one? In particular, does there exist a cycle of length two?
:::

# Statement

For a finite simple graph $G$, a *minimum* dominating set is a dominating vertex set of smallest size $\gamma(G)$. Its $\gamma$-graph, written $F(G)=G(\gamma)$, has the minimum dominating sets as vertices; two are adjacent if one is obtained from the other by replacing a single vertex by an adjacent vertex of $G$. This is the token-slide model of Fricke et al. [@fhh], not unrestricted token jumping.

**Theorem.** Every positive integer occurs as the exact period, up to graph isomorphism, of a $\gamma$-graph sequence starting with a finite connected graph. For every $q\geq2$, a graph with $2^{q+1}+3$ vertices suffices. In particular there are two nonisomorphic connected 11-vertex graphs that are each other's $\gamma$-graphs.

# Decorated odd cycles

Fix an odd integer $N=2k+1\geq5$, using indices modulo $N$. Start with core vertices $c_i$ and disjoint nonempty sets $W_i$, where $m_i=|W_i|$ and $m_0=1$. Put $$E_i=\{c_{i-1},c_i\}\cup W_i.$$ Let each $E_i$ with $i\ne0$ induce a clique, and let $E_0$ induce just the length-two path $c_{N-1}-w_0-c_0$, where $W_0=\{w_0\}$. There are no other edges. Write $X(m)$ for the resulting graph.

A set dominates $X(m)$ if and only if it meets every $E_i$. Indeed every internal vertex in $W_i$ has closed neighborhood $E_i$, proving necessity. A hit in an ordinary $E_i$ dominates every vertex of that clique, and each core vertex belongs to at least one ordinary clique. The remaining $w_0$ is dominated by a hit in $E_0$.

Each selected core vertex meets two classes and each selected internal vertex meets one. Consequently at least $k+1$ vertices are required to meet $N=2k+1$ classes. We now list all sets of size $k+1$ that meet every class. Regard the core vertex $c_i$ as the edge joining class indices $i$ and $i+1$ on a cycle of length $N$.

-   A set consisting only of core vertices has total incidence $2k+2$ on the $2k+1$ classes. Exactly one class $d$ is met twice. Both $c_{d-1},c_d$ are selected, and the remaining core edges must alternate around the cycle. This forces a unique set $S_d$ for each $d$. Conversely this alternating selection meets every class.

-   If one internal vertex $w\in W_i$ is selected, all class incidences must be exactly once. The $k$ chosen core vertices correspond to the unique perfect matching of the path obtained by deleting class $i$ from the cycle of class indices. Write this set of core vertices as $Q_i$, and the minimum dominating set as $T_{i,w}=Q_i\cup\{w\}$.

Two internal vertices would make the total class incidence at most $2k$, so no other cases are possible. Thus $\gamma(X(m))=k+1$, and the list consists exactly of the $S_d$ and $T_{i,w}$.

# The iteration acts by doubling

We verify all slides between those minimum sets. Consider a slide between two core-only sets. Removing one core edge from $S_d$ leaves at least one of its two incident classes uncovered. If both were uncovered, only the same edge could cover both. Thus the removed edge is incident with the unique doubly hit class $d$, and the inserted edge must be the other edge incident with the newly uncovered class. Removing $c_d$ and inserting $c_{d+1}$ changes $S_d$ to $S_{d+2}$; removing $c_{d-1}$ and inserting $c_{d-2}$ gives $S_{d-2}$. Both are valid minimum dominating sets. The token can slide between those core vertices in $X(m)$ exactly when their common class is not the distinguished $E_0$. Hence among the $S_d$ the edges join $S_{i-1}$ to $S_{i+1}$ for every $i\ne0$, and there are no other edges.

The only core sets adjacent to $T_{i,w}$ are obtained by replacing $w$ with $c_{i-1}$ or $c_i$, giving $S_{i-1}$ and $S_{i+1}$, respectively. Both slides are valid, including for $i=0$. For fixed $i$, the sets $T_{i,w}$ form a clique of size $m_i$ (trivial for $i=0$). For distinct $i$, the matching sets $Q_i$ are distinct, since they miss different classes, and the internal vertices are different; thus two such sets cannot differ by just one vertex. This accounts for every slide.

Now label the new core by $c'_j=S_{2j+1}$. The edge between $c'_{j-1}$ and $c'_j$ then corresponds to class $i=2j$ and carries the decoration $\{T_{2j,w}:w\in W_{2j}\}$. Since $N$ is odd, this relabeling is bijective, and the distinguished class remains $0$. We have proved the exact transformation rule $$\boxed{F(X(m))\simeq X(m'),\qquad m'_j=m_{2j\pmod N}.}
 \tag{1}$$

# Exact periods

Take $m_i=1$ for every $i$ except $m_1=2$. This gives one ordinary clique of size four and all other ordinary cliques of size three. It is necessary to distinguish the resulting graphs up to *unlabelled* isomorphism.

In any such graph the maximal cliques are exactly the ordinary $E_i$ and the two edges containing $w_0$. Indeed a clique involving an ordinary internal vertex is contained in its $E_i$; the core vertices induce a path with no triangles, and the two neighbors of $w_0$ are nonadjacent. It follows that $w_0$ is recognizable as the unique vertex incident to two maximal cliques of size two. The core vertices are precisely the vertices incident to two maximal cliques with at least one of size at least three. Joining the two neighbors of $w_0$ recovers the core cycle with its distinguished class $0$. Any isomorphism must preserve this edge and so acts on the class indices by identity or reflection $i\mapsto-i$. Conversely those actions preserving the multiplicities give isomorphisms. In particular a graph whose sole doubled decoration is at $j$ is isomorphic to the one at $1$ if and only if $j\equiv\pm1\pmod N$.

After $t$ iterations of (1), the doubled decoration is at $2^{-t}\pmod N$. Its exact first return is therefore the smallest positive $t$ for which $2^t\equiv\pm1\pmod N$. Given $q\geq2$, choose $N=2^q+1$. Then $2^q\equiv-1\pmod N$, whereas for $0<t<q$, both $2^t-1$ and $2^t+1$ are nonzero and strictly less than $N$. Thus the exact period is $q$. The number of vertices is $2N+1=2^{q+1}+3$. Fixed points for period one are provided by complete graphs. This proves the theorem.

For $q=2$ take $N=5$; the doubled decoration alternates between an edge incident with the distinguished edge and one disjoint from it, giving two distinct 11-vertex, 17-edge graphs of domination number three. For period three, $N=7$ also works because $2^3\equiv1\pmod7$ and the smaller powers are not $\pm1$; this gives a 15-vertex example. The exact periods are established without enumeration.

# Scope and earlier work

Fricke et al. [@fhh Section 5] initiated iteration of the token-slide $\gamma$-graph and gave fixed points and other examples. Hedetniemi [@hed Section 8.10, p. 131] asks both for a nontrivial cycle and specifically for a cycle of length two, within his list of ten favorite graph-theory questions. Equation (1) answers both and shows that all finite periods are attainable. This is different from the question of an unbounded or nonrepeating infinite orbit, for which Finbow, MacIssac and van Bommel [@fmb] corrected the earlier claimed example. We do not make a claim about that question or about minimum orders for given periods. The 2011 full text and 2016 chapter text were consulted, the latter from a full-text reproduction; the publisher's article metadata confirms the bibliographic details.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent searched for finite periodic examples via exact token-slide enumeration. Recognizing the structure of the period-two pair led to the decorated-odd-cycle transformation and a direct proof for every period. A standalone exact checker tested the transformation on small odd cycles and was not needed for the proof. Primary sources and recent problem databases were searched. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the full decorated-cycle construction, the classification of minimum dominating sets, all token-slide adjacencies, and the isomorphism-based exact-period argument. Separate exact Python replays verified illustrative two- and three-cycles and the small transformations. No human peer review or Lean formalization claimed.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
