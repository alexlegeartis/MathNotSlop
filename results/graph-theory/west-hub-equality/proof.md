# Original question

> Characterize the graphs for which $h(G)=h_c(G)$. *[Hamburger, Vandell and Walsh, presented by West, REGS 2007, Problem 1](https://dwest.web.illinois.edu/regs/hubno.html).*

In a finite connected simple graph $G$, a *hub* is a set $U$ such that any two vertices outside $U$ are adjacent or have a path with all internal vertices in $U$. The minimum size is $h(G)$, and the minimum over connected hubs is $h_c(G)$. We give the empty hub of a complete graph the convention $h(G)=h_c(G)=0$. Write $\gamma_c(G)$ for the minimum size of a connected dominating set. Call a nonempty induced path a *thread* if its internal vertices have degree two in $G$. Singletons and edges count as threads.

# Related Work

Walsh introduced the hub numbers (Walsh 2006). Grauman et al. proved $h\le h_c\le\gamma_c\le h+1$ and characterized the gap between $h_c$ and $\gamma_c$ when $h_c\ge4$ (Grauman et al. 2008, Theorems 2.1 and 3.3). Johnson, Slater and Walsh also studied that comparison (Johnson, Slater, and Walsh 2011). The REGS question (Hamburger, Vandell, and Walsh 2007) instead compares $h$ with $h_c$. Our proof uses the augmentation method of Grauman et al.; the new step is the restriction on the incidence patterns of the components of a minimum hub.



**Theorem 1**. *The inequality $h(G)<h_c(G)$ holds if and only if $G$ has a hub $U$ whose induced components are two or three threads, and both of these tests fail:*

1.  *From each thread, delete an interval of at most two vertices, possibly empty. Can one add vertices outside $U$, no more in total than were deleted, to obtain a connected dominating set?*

2.  *Is there a thread of order $|U|$ which itself is a hub?*

*In particular, each minimum hub in a graph with $h<h_c$ consists of two or three threads.*



# Proof

For a hub $U$ with components $P_1,\ldots,P_r$ and a vertex $v\notin U$, let $S_v$ be the set of indices $i$ for which $v$ has a neighbor in $P_i$. The hub condition means that nonadjacent exterior vertices have intersecting index sets.

#### Augmenting a hub.

For a proper hub, start with an exterior vertex $v$ and retain all components it meets. In each remaining component choose a vertex $x_i$ with an exterior neighbor $w_i$. Add $w_i$ and remove a nonroot leaf of a spanning tree of the component rooted at $x_i$. For a singleton, remove its only vertex and retain $w_i$. The retained components first give paths from every exterior vertex to $v$ with internal vertices in the new set. Each remaining component is now joined to one of those exterior vertices by its chosen attachment. The resulting set is connected and dominating, and has size at most $|U|+1$. Removed leaves are dominated by their retained parents, or by $w_i$ for singletons. This is the augmentation used in (Grauman et al. 2008, Theorem 2.1). A minimum hub can be chosen proper, since omitting one vertex always gives a hub. Since every connected dominating set is a connected hub, we obtain the stated chain.

Now suppose $U$ is disconnected and $\gamma_c(G)=|U|+1$. Attaching two components missed by $v$ through the same vertex $w$ would save one added vertex, contradicting $\gamma_c(G)>|U|$. Thus $$|S_w\setminus S_v|\le1 \qquad (v,w\notin U).
\label{eq:one-sided}$$ No component can be met by every exterior vertex. Otherwise choose $v$ meeting another component. Keep the universal component and prune one nonroot leaf (or a singleton) from that other component while augmenting as before. The universal component maintains all exterior connections and domination, so this again makes a connected dominating set of size at most $|U|$.

Every component $P_i$ is therefore missed by some $v$. For any attachment vertex $x_i$ in $P_i$ and any spanning tree rooted there, if two nonroot leaves were available we could prune both and add just one exterior neighbor in the augmentation. This saves one vertex. Hence every such tree has at most one nonroot leaf. If a component had a vertex of degree at least three, its three incident edges could be extended to a spanning tree with at least three leaves, impossible for any root. Thus a component is a path, a singleton, or a cycle. In a cycle there is a spanning path with the attachment root internal, again impossible. In a path, every attachment root must be an endpoint. This proves that the components are threads.

#### The incidence patterns.

The family $\{S_v:v\notin U\}$ has empty intersection, and its union is all $r$ indices because $G$ is connected. We claim that either all its members have size at most one, or all miss at most one index. If there is an empty or full member this follows immediately from equation (eq:one-sided). Otherwise the member sizes are equal or differ by one. In the mixed case every smaller member is contained in every larger member. A unique smaller member would give nonempty intersection. Two distinct smaller members therefore have union equal to every larger member, so the larger member is the full union and every member misses at most one index.

In the equal-size case, take distinct members $A,B$, and write $I=A\cap B$ and $J=A\cup B$. Every member either contains $I$ or is contained in $J$: if it omits an element of $I$, it must contain both elements of $J\setminus I$ by equation (eq:one-sided), and then its size allows no element outside $J$. A member containing $I$ and extending outside $J$ and a member inside $J$ missing an element of $I$ cannot coexist, because their one-sided difference has size at least two. Thus either all members contain $I$, or all are contained in $J$. The empty-intersection or full-union condition yields the claim.

The first possibility, $|S_v|\le1$, is impossible. Choose exterior vertices $v,w$ meeting different components. They are adjacent, and every exterior vertex is adjacent to at least one of them, or is one of them. Use these two vertices as attachments to their components, pruning one vertex from each as above. In each other component prune one vertex and add one exterior attachment. Those other attachments are adjacent to $v$. The result is connected and dominating with size at most $|U|$, a contradiction.

We are left with the case in which every exterior vertex misses at most one component. If $r\ge4$, start with any exterior $v$. If $v$ meets all components, prune one vertex in one component. Every exterior vertex still meets an unchanged component. If $v$ misses $P_i$, augment there using an exterior attachment and prune one vertex in any other component that $v$ meets. There are at least two unchanged components, both met by $v$, and every exterior vertex meets at least one of them. They maintain domination and the connections to $v$ even after pruning. Both constructions give a connected dominating set of size at most $|U|$. Consequently $r\in\{2,3\}$.

#### The two tests.

Take a hub $U$ whose induced components are two or three threads. A connected dominating set $D$ of size at most $|U|$ must contain an exterior vertex: a set lying only in $U$ would be confined to one component and fail to dominate another. Thus any component of the intersection of $D$ with a thread reaches a thread endpoint, since no internal vertex has an exterior neighbor. The omitted vertices of that thread form one interval. An interval of three or more would have an internal vertex with both neighbors omitted, contradicting domination. Hence the first test asks exactly whether $\gamma_c(G)\le |U|$.

If the first test fails, the chain gives $\gamma_c(G)=|U|+1$ and $h(G)=|U|$. A connected hub $W$ of size $|U|$ would not dominate. A vertex $y$ undominated by $W$ is adjacent to every other vertex outside $W$ by the hub property. Choose any exterior neighbor $x$ of $W$ and root a spanning tree of $G[W]$ at a neighbor of $x$ in $W$. Two nonroot leaves could be removed and replaced by $x,y$ to yield a connected dominating set of size $|W|$. As in the preceding spanning-tree argument, the impossibility of this replacement shows that $W$ is a thread. Thus the second test, after the first fails, asks exactly whether $h_c(G)=h(G)$. Conversely, if $h<h_c$, every minimum hub is disconnected and satisfies $\gamma_c=h+1$, so by the component analysis it is a candidate and both tests fail. This completes the characterization.

#### Sharpness of three threads.

Take independent centers $c_1,c_2,c_3$ and independent classes $A_1,A_2,A_3$ of size at least two, with each vertex of $A_i$ adjacent precisely to the other two centers. The three centers form a hub, and this is the only hub of size at most three. With no selected center, two exterior leaves have no path through the selected vertices. With only $c_j$ selected, any exterior leaf in $A_j$ has no selected neighbor and cannot reach another exterior leaf. If all of $A_j$ is selected, those leaves use both remaining places and neither joins $c_j$. Then a missing center $c_i$ cannot reach an exterior leaf in $A_i$, since that leaf’s only selected neighbor is $c_j$. With $c_j,c_k$ selected and $c_i$ missing, the path from $c_i$ to an exterior vertex of $A_i$ requires a selected leaf outside $A_i$. But exterior leaves of $A_j$ and $A_k$ can communicate only if the two selected centers are joined by a selected leaf of $A_i$. Thus the minimum hub has three components, and $h=3<h_c=4$.

#### Recognition.

A thread of order at least two is enumerated by choosing a directed first edge and an ending position while following the unique continuation at each degree-two internal vertex; retain only induced paths. Thus the path families are polynomial in number. The first test involves at most six deleted and six added vertices, and the second ranges only over individual threads. This gives a polynomial-time recognition test for the equality, without computing either optimum.

# AI Usage

OpenAI Dot derived the contact-set restriction and bounded-path characterization, wrote the proof, and compared its formulation with the earlier hub-number literature.

# AI Reviewers

A separate OpenAI Dot analysis independently checked the full 2007 scope, simultaneous pruning and singleton cases, the incidence-family classification, and both directions of the two-test characterization.





Grauman, Tracy, Stephen G. Hartke, Adam Jobson, Bill Kinnersley, Douglas B. West, Lesley Wiglesworth, Pratik Worah, and Hehui Wu. 2008. “The Hub Number of a Graph.” *Information Processing Letters* 108 (4): 226–28. <https://doi.org/10.1016/j.ipl.2008.05.022>.





Hamburger, Peter, Chris Vandell, and Matt Walsh. 2007. “Hub Number, Problem 1.” Presented by Douglas B. West, REGS in Combinatorics, University of Illinois. <https://dwest.web.illinois.edu/regs/hubno.html>.





Johnson, Peter D., Jr., Peter Slater, and Matt Walsh. 2011. “The Connected Hub Number and the Connected Domination Number.” *Networks* 58 (3): 232–37. <https://doi.org/10.1002/net.20433>.





Walsh, Matt. 2006. “The Hub Number of a Graph.” *International Journal of Mathematics and Computer Science* 1: 117–24. <https://future-in-tech.net/R-Walsh.pdf>.




