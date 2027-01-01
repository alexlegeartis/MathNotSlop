# When the Hub Number Equals the Connected Hub Number (2007)

Alexey Kravatskiy  
Research led by OpenAI Dot  
Note 461. First published 22 December 2026; revised 1 January 2027.

**Abstract.** We prove a structural characterization of the finite connected graphs whose minimum hub sets are all disconnected, answering Problem 1 posed by Hamburger, Vandell and Walsh at REGS 2007. In such a graph every minimum hub has two or three induced path components with degree-two internal vertices. Two finite tests determine whether joining these paths can preserve their total size. It suffices to inspect deletions of at most two consecutive vertices per path and then to test individual paths of the original total order. This gives a polynomial-time recognition method without computing either optimum.

Throughout, graphs are finite, nonempty, connected and simple. A *hub* in a graph $G$ is a vertex set $U$ such that any two distinct vertices outside $U$ are joined by a path whose internal vertices belong to $U$. Write $h(G)$ for the minimum hub cardinality, $h_c(G)$ for the minimum connected hub cardinality, and $\gamma_c(G)$ for the minimum connected dominating set cardinality. A complete graph has $h=h_c=0$ under Walsh's convention [6, Corollary 3.2]. The question of Hamburger, Vandell and Walsh was presented by West at REGS 2007:
> Characterize the graphs for which $h(G)=h_c(G)$.
> [Hub Number (2006), Problem 1, REGS 2007](https://dwest.web.illinois.edu/regs/hubno.html).

The earlier term *weak connecting set*, attributed to Newman-Wolfe, Dutton and Brigham [5] by Mathad and Puneeth [4, p. 753], denotes the same object. Walsh [6, Corollary 3.2, Theorems 3.4–3.7 and 4.6] characterized equality at zero and one and obtained equality for several graph families and in the extremal diameter case.

Grauman et al. [1, Theorems 2.1, 3.3 and 3.4] proved
$$
 h\le h_c\le\gamma_c\le h+1
$$
and gave polynomial-time recognition of $h_c=\gamma_c$. Johnson, Slater and Walsh [2] also characterized that comparison. Liu, Wang, Wang and Yen [3, §§2–3] gave sufficient conditions for equality on general graphs and established $h=h_c$ on the class of co-comparability graphs. Here we consider all connected graphs. A *thread* is a nonempty induced path all of whose internal vertices have degree two in $G$; a singleton or an edge is allowed. The connected-hub path restriction used below occurs in the proof of [1, Theorem 3.3]. A frontier-counting version of their augmentation argument lets us control the components of a disconnected hub and gives the following exact criterion.

**Theorem 1.** The inequality $h(G)<h_c(G)$ holds if and only if there is a hub $U$ having two or three components in $G[U]$, each a thread, for which both tests below fail.

1. Delete one interval of at most two vertices, possibly empty, from each component thread. Can at most as many vertices of $V(G)\setminus U$ be added as were deleted, so that the resulting set is connected and dominating?
2. Is there a thread of order $|U|$ which is itself a hub?

Moreover, if $h<h_c$, every minimum hub is of this form. Three components can be necessary, and the criterion permits polynomial-time recognition of equality.

**Proof.** *The frontier bound.* The frontier of a nonempty connected vertex set $S$ is
$$
B(S)=\{z\notin S:\text{\(z\) has a neighbor in \(S\)}\}.
$$
Suppose $S$ does not dominate. By connectivity there is an edge from $S\cup B(S)$ to its complement. Its endpoint $x$ on the first side must belong to $B(S)$, since a neighbor of $S$ is already in $S\cup B(S)$. Let $y$ be its other endpoint. Replacing $S$ by $S\cup\{x\}$ preserves connectivity, removes only $x$ from its old frontier, and adds $y$ to the frontier. Repeating this operation until the set dominates gives a connected dominating set $D$ with
$$
|D|\le |V(G)|-|B(S)|.
\tag{1}
$$
In particular, for a given hub $U$, if the exterior vertices of a connected set $S$ are exactly $A=S\setminus U$ and every other exterior vertex is on its frontier, it suffices to find $|A|$ frontier vertices inside $U$ to obtain $|D|\le |U|$.

*Augmenting a hub.* Write $X=V(G)\setminus U$. For $v\in X$, let $S_v$ be the family of components of $G[U]$ touched by $v$ (having a neighbor of $v$). The hub condition means that two distinct nonadjacent exterior vertices share a touched component. Conversely, a shared component supplies the required path. Consider the connected set
$$
T_v=\{v\} \cup\bigcup_{C\in S_v} C .
$$
Every other exterior vertex is on the frontier of $T_v$: it is either adjacent to $v$, or touches a component in $S_v$. By (1) there is a connected dominating set of size at most $|U|+1$. If $X$ is empty, the same statement is immediate by taking $D=U$. Since every connected dominating set is a connected hub, we recover the known inequalities
$$
h\le h_c\le\gamma_c\le h+1.
\tag{2}
$$
Call a hub *hard* when no connected dominating set of size at most $|U|$ exists. By (2) a hard hub is necessarily proper and has $|U|=h=\gamma_c-1$. Throughout the next steps assume $U$ is hard and disconnected, so that there are at least two components. Every component has an exterior neighbor because $U\ne V(G)$ and $G$ is connected.

*Counting the components.* If $w\ne v$ touches two components missed by $v$, note that $w$ is already on the frontier of $T_v$. The connected set $T_v\cup\{w\}$ keeps all exterior vertices other than $v,w$ on its frontier, and gains at least two frontier vertices inside the two missed components. The bound (1) contradicts hardness. Thus
$$
|S_w\setminus S_v|\le 1\quad(v,w\in X).
\tag{3}
$$
Suppose some $v$ touches at least three components. Remove one of those components from $T_v$, leaving at least two retained components. Every exterior vertex other than $v$ still touches a retained component by (3). A neighbor of $v$ in the removed component now furnishes one additional frontier vertex in $U$. The bound (1) is again a contradiction, so every $S_v$ has size at most two.

No component can be touched by every exterior vertex. If $C$ were universal, choose $v$ touching a different component $C'$. The connected set $\{v\}\cup C$ has all other exterior vertices on its frontier, and also a neighbor of $v$ in $C'$, again contradicting (1). When the component exterior neighborhoods of a minimum hub are pairwise disjoint, equality already follows from [3, Lemma 2.2]. We exclude this case directly: suppose all $S_v$ have size at most one. Choose $v,w$ touching distinct components. Their contact sets are disjoint singletons, so the hub condition forces adjacency. Any other exterior vertex is adjacent to at least one of $v,w$: nonadjacency to both would force it to touch both distinct components. The connected set $\{v,w\}$ then has all other exterior vertices on its frontier and one neighbor in each of the two components, contradicting (1).

We can now bound the number of components without classifying general set systems. There is a contact pair $\{a,b\}$. Since neither $a$ nor $b$ is universal, some contact set $B$ omits $a$ and some contact set $C$ omits $b$. By (3), $b\in B$ and $a\in C$. If $B=\{b\}$, then (3) and $b\notin C$ imply $C=\{a\}$, and conversely. Every contact set meets $\{a,b\}$; if it also contained an element outside that pair, it would differ in at least two elements from one of the opposite singletons. Hence all contacts are contained in the pair. In the remaining case $B=\{b,c\}$ for $c\notin\{a,b\}$, and $C=\{a,c\}$ by (3). Every contact meets all three pairs $\{a,b\},\{b,c\},\{a,c\}$. A set of size at most two having a point outside the triple cannot do so, since the intersection of the three pairs is empty. All contacts therefore lie in $\{a,b,c\}$. Each component is touched, so $G[U]$ has two or three components.

*The form of the components.* It remains to show that they are threads. Let $P$ be a component and $r\in P$ an attachment vertex, i.e. a vertex with an exterior neighbor $w$. Choose $v\in X$ missing $P$, possible by the absence of universal components. In particular $v\ne w$. For any connected $Q\subseteq P$ containing $r$, the set $T_v\cup\{w\}\cup Q$ is connected: $w$ is on the frontier of $T_v$, and it has a neighbor $r$ in $Q$. All exterior vertices except $v,w$ lie on its frontier. The frontier inside $P\setminus Q$ therefore has at most one vertex, or (1) would yield a connected dominating set of size at most $|U|$.

Here is the elementary consequence of this rooted frontier condition. In a finite connected graph $P$, suppose every connected subset containing $r$ has at most one frontier vertex in $P$. If $P$ is a singleton, it is a path. Otherwise $r$ has exactly one neighbor $s$ in $P$, by applying the condition to $\{r\}$ and using connectivity. Deleting $r$ leaves a connected graph: no simple path between remaining vertices can pass through a vertex of degree one. Every connected subset of $P\setminus\{r\}$ containing $s$ satisfies the same frontier bound there, because adjoining $r$ gives a connected subset containing $r$ with the same frontier in the remainder. Induction shows that $P\setminus\{r\}$ is an induced path starting at $s$, and hence $P$ is an induced path starting at $r$. Apply this to any attachment vertex. No internal path vertex can be an attachment, since its two path neighbors violate the frontier bound for the singleton consisting of that vertex. There are no edges between distinct components of $G[U]$. Thus internal path vertices have exactly two neighbors in $G$, which proves the thread claim.

We also require the connected version: if a hard hub $W$ is nonempty and connected, it is a thread. It cannot dominate, so there is $y\notin W$ with no neighbor in $W$. The hub condition forces $y$ to be adjacent to every other exterior vertex. For any attachment vertex $r\in W$ with exterior neighbor $x$, we have $x\ne y$. For a connected subset $Q\subseteq W$ containing $r$, the set $\{x,y\}\cup Q$ is connected and all other exterior vertices are on its frontier. The same count (1) forces the rooted frontier inside $W\setminus Q$ to have size at most one. Since $W$ is nonempty, proper and connected, it has an attachment vertex. The preceding rooted argument proves the connected version.

*The two tests.* To finish the equivalence, let $U$ be any hub with two or three thread components. A connected dominating set $D$ cannot be contained in $U$, since a connected subset of $U$ lies in one component and cannot dominate another. In the linear order along a thread, no retained vertex can lie between two omitted ones. Indeed, the part of $D$ between two such omitted vertices could not be connected in $G[D]$ to a vertex outside that interval: internal thread vertices have no neighbors except their consecutive path neighbors. Hence the omitted vertices form one interval, possibly empty. If it has length at least three, its middle internal vertex is not dominated, because the two neighbors are also omitted. The interval has length at most two. In addition,
$$
|D|\le |U|\quad\Longleftrightarrow\quad |D\setminus U|\le |U\setminus D|.
$$
Consequently the first test succeeds exactly when there is a connected dominating set of size at most $|U|$.

If the first test fails, $U$ is hard, hence $|U|=h=\gamma_c-1$ by (2). A connected hub of size $|U|$, if one exists, is also hard, and is nonempty because $U$ has at least two components. It must be a thread by the connected version of the argument. Conversely, a thread which is a hub of order $|U|$ is such a connected hub. Thus the second test, when the first fails, succeeds exactly when $h_c=h$. If both fail, $h<h_c$. Conversely, if $h<h_c$, every minimum hub is nonempty, disconnected, and hard by (2); the component theorem applies, and neither test can succeed. This proves the equivalence.

*Sharpness.* Walsh [6, p. 118] gives the 3-cube as a graph with $h=3<h_c=4$. To show that three components are in fact necessary in our characterization, take three independent center vertices $c_1,c_2,c_3$ and an independent union of leaf classes $A_1,A_2,A_3$, each of size at least two. A leaf in $A_i$ is adjacent to the other two centers, and to no other vertices. This graph is connected, and the three centers form a hub: distinct leaves have a common neighboring center. They are the only hub of size at most three. To see this, note that at least three leaves remain exterior for any set of size at most three, and every exterior leaf of a hub must therefore have a selected neighboring center, to reach another exterior leaf. This rules out a set with no center. With only one selected center $c_j$, every leaf of $A_j$ must be selected. The size bound then forces the set to consist of $c_j$ and the two leaves of $A_j$. These selected vertices are independent. If $i\ne j$, the missing center $c_i$ cannot reach an exterior leaf of $A_i$ via that independent set: its selected neighbors are leaves, whereas that leaf's sole selected neighbor is $c_j$. With two selected centers $c_j,c_k$ and missing center $c_i$, every class has an exterior leaf, since at most one leaf is selected. A path from $c_i$ to an exterior leaf of $A_i$ requires a selected leaf of a different class. But a path between exterior leaves in $A_j,A_k$ requires the selected centers to be joined by a selected leaf in $A_i$. A single selected leaf cannot meet both requirements. Thus all three centers must be selected. They form a disconnected minimum hub with three singleton components, and (2) yields $h=3<h_c=4$.

*Recognition.* Finally, put $n=|V(G)|$ and suppose that the graph is given explicitly, for instance by its adjacency matrix. Enumerate threads by choosing a starting vertex, a second vertex (for a singleton it may repeat the first), and a length between one and $n$. At each step follow the neighbor of the current vertex other than the preceding vertex, taking the first available in a fixed ordering of $V(G)$ and rejecting an incomplete sequence. Retain only sequences without repetitions whose edges are exactly the consecutive pairs, and for which each internal vertex has no neighbor outside the sequence. Every thread appears: at each internal vertex the next neighbor is uniquely determined. There are at most $n^3$ thread candidates and at most $n^9$ unions of three candidates, allowing repeats to include the two-component case. For each such union, check that it is a hub and has the required thread components. There are at most six omitted vertices and six added vertices to examine in the first test; all subsets of size at most six are represented by six entries from $V(G)$ together with a blank symbol, so there are at most $(n+1)^6$ possibilities of each kind. It is equivalent to test all these small edits, retaining the addition/deletion size budget and checking connected domination: the interval restriction holds automatically for a successful edit by the preceding argument. The second test ranges over the individual thread candidates. Connectedness and domination are tested by ordinary graph traversal and adjacency checks. To test the hub property, find the induced components and check the contact condition for every exterior pair. All enumerations and tests have polynomial size. The equality criterion therefore recognizes $h=h_c$ in polynomial time.

□

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/2406d1f2db77d62e357df9df42e49398286a5f47/results/graph-theory/west-hub-equality/lean) verifies the equivalence and minimum-hub assertion, sharp family and soundness, completeness and cardinality bounds of the candidate enumerations. It uses actual graph paths, induced connectivity, degrees and attained minima on arbitrary finite connected simple graphs, including the complete-graph convention. Polynomial running time uses ordinary traversal costs; no certified executable or machine-level time bound is claimed. All 17 modules were independently replayed successfully. The 18 reported declarations use only standard Lean axioms, with no additional mathematical assumptions.

## AI Usage

OpenAI Dot developed the component restriction and bounded-path criterion, simplified the proof by frontier counting, and implemented the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, literature and formal correspondence, and independently replayed Lean. This is not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/4fa237fe6921d0857005c51b4dde756928ca0791/results/graph-theory/west-hub-equality/note.pdf) used spanning-tree pruning and a broader contact-family argument. We use frontier counting, direct contact pairs and rooted induction to match the formal proof. The conclusions are unchanged; earlier terminology and restricted-class results are now credited.

## References

1. Tracy Grauman, Stephen G. Hartke, Adam Jobson, Bill Kinnersley, Douglas B. West, Lesley Wiglesworth, Pratik Worah, and Hehui Wu. *The hub number of a graph*. Information Processing Letters, 108(4):226–228, 2008. [doi:10.1016/j.ipl.2008.05.022](https://doi.org/10.1016/j.ipl.2008.05.022)
2. Peter Johnson, Peter Slater, and Matt Walsh. *The connected hub number and the connected domination number*. Networks, 58(3):232–237, 2011. [doi:10.1002/net.20433](https://doi.org/10.1002/net.20433)
3. Jia-Jie Liu, Cindy Tzu-Hsin Wang, Yue-Li Wang, and William Chung-Kung Yen. *The hub number of co-comparability graphs*. Theoretical Computer Science, 570:15–21, 2015. [doi:10.1016/j.tcs.2014.12.011](https://doi.org/10.1016/j.tcs.2014.12.011)
4. Veena Mathad and S. Puneeth. *On average hub number of a graph*. Communications in Mathematics and Applications, 15(2):753–763, 2024. [doi:10.26713/cma.v15i2.2664](https://doi.org/10.26713/cma.v15i2.2664)
5. R. E. Newman-Wolfe, R. D. Dutton, and R. C. Brigham. *Connecting sets in graphs—a domination-related concept*. Congressus Numerantium, 67:67–76, 1988.
6. Matthew Walsh. [*The hub number of a graph*](https://future-in-tech.net/R-Walsh.pdf). International Journal of Mathematics and Computer Science, 1(1):117–124, 2006.
