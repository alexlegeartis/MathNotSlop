# Question and classification

Karasová and Vejnar (Karasová and Vejnar 2025, Question 28; preprint v2, Question 27) ask:

> *Characterize those topological graphs with witnessing number two.*

For a compact space $X$, a finite collection of continuous self-maps witnesses a topological fractal if their images cover $X$ and the largest diameter of an image under a composition of $n$ maps tends to zero as $n\to\infty$. The witnessing number is the least size of such a collection. We consider the nondegenerate connected finite graphs of the question; multiple edges and loops are allowed.



**Theorem 1**. *The circle has witnessing number three. Every other nondegenerate connected finite graph has witnessing number two. In the latter case the two maps can be chosen piecewise linear and strictly contractive for one common graph path metric.*



A single witnessing map would be surjective, and so would all its iterates. Thus a nondegenerate compactum needs at least two maps. Vejnar (Vejnar 2026, Theorem 1.2 and Corollary 1.3) established the circle case, including the obstruction for arbitrary continuous maps and compatible metrics. We use it as a prior theorem. It remains to construct the two maps in the other cases. An edgewise speed bound $q<1$ suffices for a global $q$-Lipschitz bound: apply it along a shortest path and sum the image lengths.

# Graphs with a bridge

Give a bridge $e$ length one and give the other edges positive lengths of total $s<1/10$. Removing the interior of $e$ leaves two connected rooted graphs $K_0,K_1$, rooted at the respective endpoints $0,1$ of $e$. Each $K_i$ has a closed walk from its root covering every edge and of length at most $2s$: double each edge and take an Euler tour. For a single vertex take the constant walk.

On the source edge $e=[0,1]$, let $F_0$ traverse the $K_0$ tour and then follow $e$ from $0$ to $1/2$. Let $F_1$ follow $e$ from $1/2$ to $1$ and then traverse the $K_1$ tour. Parametrize each path at constant speed. On $K_0$ and $K_1$ extend each map constantly by its respective value at the adjoining endpoint of $e$. The two speeds on $e$ are at most $1/2+2s<1$, and the two images cover the graph.

# Graphs with at least two independent cycles

Select a spanning tree and two distinct edges $e,h$ outside it. Give $e$ length $L=4$, give $h$ length one, and give all remaining edges positive lengths with sum $s<1/20$. Let $K$ be the graph left after removing the interiors of $e,h$; it contains the spanning tree. Write $H=K\cup h$, and use $[0,L]$ as edge coordinates on $e$, even if its endpoints coincide as vertices.

There is a closed tour of $H$, based at endpoint $0$ of $e$, of length $$T\le 1+4s .$$ Indeed, go through $K$ to one end of $h$, traverse $h$ once, and return through $K$ from its other end. The two connecting paths can each be chosen of length at most $s$. Append a doubled-edge tour of $K$ of length $2s$. This is where the second independent cycle is used: removing $h$ has not disconnected $K$ from either endpoint.

Set $$r=\tfrac25,\qquad a=\tfrac L2-\tfrac T4,\qquad b_0=a-r,\qquad b_1=L-r .$$ Then $T<4r$ and $0<b_0<a<b_1<L$. For $i=0,1$, map $K$ constantly to $b_i$ on $e$. On $h$, let $F_i$ go from $b_i$ to $b_i+r$ and back on $e$ at constant speed $2r=4/5$. Complete the maps on the source edge $e$ as follows:

- $F_0$ goes from $b_0$ down $e$ to $0$, traverses the closed tour of $H$, and returns up $e$ to $b_0$.

- $F_1$ follows $e$ from $b_1$ to $a$ and back to $b_1$.

The two paths have respective lengths $2b_0+T$ and $2(b_1-a)$, both equal to $L-2r+T/2<L$. Traversing each at constant speed makes both maps strict contractions. All endpoint values agree with the prescriptions on $K$, including when $e$ or $h$ is a loop. The first map covers $H$ and $[0,a]$; the second covers $[a,L]$. This proves the claimed covering.

A nondegenerate tree has a bridge. A connected graph with exactly one independent cycle consists of that cycle with trees attached, so unless it is a circle it also has a bridge. The two constructions exhaust the positive cases.

# Related work and scope

Karasová and Vejnar already showed that an arbitrary Peano continuum with uncountably many cut points has two topological witnesses (Karasová and Vejnar 2025); the bridge case follows, even without the explicit length metric above. Their three-map upper bound for graphs and Vejnar’s later circle theorem leave the classification asked in the quoted question. The construction here supplies the remaining case with at least two independent cycles. This is a result about self-maps of finite graph realizations, not graph-directed iterated function systems. A singleton has witnessing number one.

# AI Usage

OpenAI Dot developed the two-edge length assignment, the covering walks and the complementary bridge construction. The circle theorem is cited as prior work.

# AI Reviewers

A separate OpenAI Dot research pass checked the published question, the circle priority, the covering in both graph constructions and the strict Lipschitz bounds. No human or proof-assistant verification is claimed.





Karasová, Klára, and Benjamin Vejnar. 2025. “Topological Fractals Revisited.” *Chaos, Solitons and Fractals* 192: 115848. <https://doi.org/10.1016/j.chaos.2024.115848>.





Vejnar, Benjamin. 2026. “The Circle as a Topological Fractal.” arXiv:2609.21611. <https://doi.org/10.48550/arXiv.2609.21611>.




