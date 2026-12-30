# Bounded facet connectivity in complements of hypercuts (2015)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

Complements of simplicial hypercuts need not become highly connected as the number of vertices grows. For every $d\geq2$ and $n\geq d+4$, we construct a $d$-hypercut over any field of characteristic different from two whose complementary facet graph has vertex connectivity at most $2d-2$ for even $d$ and $2d$ for odd $d$. The construction glues simple two-cycles, takes their signed complements, and duplicates vertices without increasing the degree of a prescribed facet. We also prove a sharp field-independent lower bound of two for the connectivity in dimension two when $n\geq5$, attained over the rationals. These results constrain the strengthening proposed by Newman and Rabinovich: in any fixed dimension a universal lower bound cannot grow without bound in $n$.

## Original question
Newman and Rabinovich [Newman and Rabinovich (2015), p. 8, following Corollary 4.3](https://arxiv.org/pdf/1502.02232v1) proved that the facet graph of the complement of a $d$-hypercut is $(d-1)$-connected, and asked whether this bound can be substantially improved for $d\geq2$. In their manuscript dated 26 July 2018, the statement after Corollary 4.8 is more specific [Newman and Rabinovich (2018), p. 7](https://cs.haifa.ac.il/~ilan/online-papers/connectivity_facet_graph.pdf):
> We conjecture that for $d\geq2$ the above bound is not tight, and that it should involve $n$ as well.
The article appeared in the *Israel Journal of Mathematics* in 2019 [Newman and Rabinovich (2019)](https://doi.org/10.1007/s11856-019-1923-1). We show that for every fixed $d$ the minimum connectivity over rational hypercuts stays bounded as $n$ increases. We also determine the sharp field-independent bound in dimension two. This answers the suggested direction of growth in $n$; bounded improvements depending on $n$, and the optimal bound for higher dimensions, are not excluded.

Let $K_n^{(d)}$ denote the family of all $(d+1)$-subsets of an ordered set of $n$ vertices. Work over a field $\mathbb F$. A $d$-hypercut is the support of a nonzero $d$-cocycle minimal under support inclusion in the complete simplex, equivalently a cocircuit of the simplicial $d$-matroid. For a family $K$ of $d$-faces, the facet graph $G_d(K)$ has a vertex for each face of $K$, adjacent when two faces share a $(d-1)$-face. Its ordinary vertex connectivity is denoted by $\kappa$, with $\kappa(K_m)=m-1$.

**Theorem.**
For every $d\geq2$ and $n\geq d+4$, and every field of characteristic different from two, there is a $d$-hypercut $H$ such that
$$
\kappa\bigl(G_d(K_n^{(d)}\setminus H)\bigr)\leq
\begin{cases}2d-2,&d\text{ even},\\2d,&d\text{ odd}.\end{cases}
$$
For $d=2$ and $n\geq5$, every 2-hypercut over every field has a 2-connected complementary facet graph. This lower bound is attained over $\mathbb Q$ for all $n\geq5$.


## Complement duality and simple cycles
Orient faces as alternating tuples. A $k$-cycle is a $k$-chain $C$ with $\partial C=0$. It is simple if every cycle supported on $\operatorname{Supp}C$ is a scalar multiple of $C$. Over a field this is equivalent to support minimality: a linear combination of nonproportional chains can cancel a nonzero coefficient.

We use the signed complement duality of [Newman and Rabinovich (2015), Lemma 3.2](https://arxiv.org/pdf/1502.02232v1) and [Newman and Rabinovich (2018), Lemma 3.4](https://cs.haifa.ac.il/~ilan/online-papers/connectivity_facet_graph.pdf). On an ordered set of $m$ vertices, send an oriented $k$-face to its complementary $(m-k-2)$-face, with the sign of the concatenation of the increasing face and its increasing complement, relative to the ambient order. This sends boundary to coboundary up to a dimension-dependent global sign, since deleting a vertex of the original face corresponds to adding it to the complement. It is an invertible linear map and preserves support inclusion after complementing faces. Hence a simple $k$-cycle gives a simple $(m-k-2)$-cocycle, i.e., a hypercut. The facet graphs are identified by complementary faces, as adjacency of subsets of fixed cardinality is preserved by complementation.

## A family of simple two-cycles
For every $k\geq2$ we construct a simple 2-cycle $C$ on exactly $k+3$ vertices,
$$
V=\{a,b,z\}\cup X,\qquad |X|=k,
$$
such that every triangle $abx$ for $x\in X$ is present, $abz$ is absent, and some triangle $azc$ with $c\in X$ is present. We also prescribe the number of missing triangles of the form $azx$ or $bzx$:
$$
M(C)=\#\{(u,x):u\in\{a,b\},\ x\in X,\ uzx\notin\operatorname{Supp}C\}.
$$
We require $M(C)=2k-2$ for even $k$ and $M(C)=2k-4$ for odd $k$.

**The base $k=2$.**
Take the oriented boundary of the tetrahedron $abx_1x_2$ and subdivide its triangular face $ax_1x_2$ by the new vertex $z$, with the three coherent orientations. It is a triangulated sphere, so the fundamental 2-cycle is simple: each edge belongs to two triangles, the boundary condition fixes their coefficient ratio, and the triangle adjacency graph is connected. Both $abx_i$ and $azx_i$ occur, while $abz$ and the two $bzx_i$ do not. Thus $M(C)=2$. Choose $azx_1$ as distinguished triangle.

**The base $k=3$.**
On the six numbered vertices $0,1,\ldots,5$, define an alternating edge cochain $\ell$ by $\ell_{0i}=0$ and the following values:
$$
\begin{array}{c|rrrrrrrrrr}
ij&12&13&14&15&23&24&25&34&35&45\\ \hline
\ell_{ij}&0&0&-1&-1&1&0&1&-1&0&0.
\end{array}
$$
Write $\omega=\delta\ell$, so $\omega_{ijk}=\ell_{ij}+\ell_{jk}-\ell_{ik}$ for $i<j<k$. The zero triangles are precisely
$$
012,\ 013,\ 024,\ 035,\ 045,\ 134,\ 145,\ 234,\ 235.
$$
Every other value is in $\{-1,1,2\}$, and is nonzero if the characteristic is different from two.

Every 2-cocycle on a full simplex is an edge-cochain coboundary. Subtracting a vertex gradient we may arrange that the five edges incident to 0 have value zero. If such a cocycle is supported on $\operatorname{Supp}\omega$, the displayed nine zero constraints yield
$$
\begin{aligned}
\ell_{12}=\ell_{13}=\ell_{24}=\ell_{35}=\ell_{45}&=0,\\
\ell_{34}=\ell_{15}&=\ell_{14},\\
\ell_{23}=\ell_{25}&=-\ell_{14}.
\end{aligned}
$$
The four last equalities follow from triangles $134,145,234,235$. Thus the allowed cochains depend on one scalar, so $\omega$ is simple.

Take its signed complement, a simple 2-cycle $C$, and relabel $a=3$, $b=4$, $z=5$, $X=\{0,1,2\}$. The complements of $abx$ are $015,025,125$, which are nonzero for $\omega$; the complement of $abz$ is $012$, which is zero. The triangle $az0$ has complement $124$, hence is present. Among the six triangles $azx,bzx$, the missing ones are $135$ and $245$, whose complements are $024$ and $013$. Consequently $M(C)=2=2k-4$.

**The step from $k$ to $k+2$.**
Let $t=azc$ be the distinguished present triangle. Add two vertices $u,v$ and take the oriented sphere cycle $S$ obtained by subdividing the face $auv$ of the tetrahedron boundary on $a,b,u,v$ by $c$, and then subdividing the resulting face $auc$ by $z$. Its triangles are
$$
abu,\ abv,\ buv,\ avc,\ uvc,\ auz,\ acz,\ ucz.
$$
Only $t=acz$ belongs to the old vertex set. The shared edges between $C$ and $S$ are exactly $ab,ac,az,cz$: the triangle $t$ together with the pendant edge $ab$.

Choose $\lambda\ne0$ so that the coefficient of $t$ cancels in $C'=C+\lambda S$. This is a cycle, whose support is the union of the two supports minus $t$. To prove it simple, let $Y$ be any cycle supported on $C'$. Partition its triangles as $Y=Y_C+Y_S$ according to their originating support. Then $\partial Y_C=-\partial Y_S$ is supported on the shared edges. A 1-cycle on this graph is a scalar multiple of $\partial t$, because the pendant edge has coefficient zero in a 1-cycle. Thus for some $\mu$,
$$
\partial Y_C=\mu\partial t,\qquad \partial Y_S=-\mu\partial t.
$$
The cycles $Y_C-\mu t$ and $Y_S+\mu t$ are supported on $C$ and $S$, respectively. The sphere $S$ is simple by the same incidence argument as the first base, and $C$ is simple by induction. Hence $Y_C-\mu t=\alpha C$ and $Y_S+\mu t=\beta S$. Neither $Y_C$ nor $Y_S$ contains $t$, whence comparing the coefficients of $t$ gives $\alpha C(t)+\beta S(t)=0$, or $\beta=\lambda\alpha$. Adding yields $Y=\alpha C'$. This also proves simplicity when $\mu=0$.

All old $abx$ survive and the new $abu,abv$ occur, while $abz$ is still absent. The triangle $azu$ is present and may serve as the next distinguished triangle. Of the old triangles $azx,bzx$ exactly $azc$ disappears; among the four new possibilities exactly $azu$ occurs. The number of present spokes is unchanged and the missing count increases by four. This proves both formulas for $M(C)$ by induction.

## Hypercuts and vertex duplication
Set $k=d+1$ and apply the construction on the $d+4$ vertices of $V$. Signed complement gives a simple $d$-cocycle $\omega$, and hence a $d$-hypercut $H=\operatorname{Supp}\omega$. Its complement contains the $d$-face $\sigma=X$, since the complementary triangle $abz$ is absent from $C$.

Every neighbor of $\sigma$ is of the form $\sigma-\{x\}+\{t\}$, where $x\in X$, $t\in\{a,b,z\}$. For $t=z$ the complementary triangle is $abx$, which is present in $C$; all these neighbors therefore belong to $H$. For $t=a,b$ the complementary triangles are $bzx,azx$ respectively, so exactly $M(C)$ neighbors remain in the complementary facet graph. The degree of $\sigma$ there is $2d-2$ for even $d$ and $2d$ for odd $d$.

The following duplication argument extends the construction to all larger vertex sets, without raising the degree of $\sigma$.

**Lemma.**
Let $\omega$ be a simple $d$-cocycle on a full simplex containing a vertex $z$. Add a vertex $w$, and pull $\omega$ back under the simplicial map $\pi$ that sends $w$ to $z$ and fixes all old vertices. Then $\omega'=\pi^*\omega$ is simple.

**Proof.**
In alternating notation set $\omega'(v_0,\ldots,v_d)=\omega(\pi v_0,\ldots,\pi v_d)$, with value zero when any entries repeat. Since $\pi$ induces a chain map, $\omega'$ is a cocycle. Let $\eta$ be any cocycle supported on its support. Restriction to the old vertices is a scalar multiple $c\omega$. On every face containing both $w,z$ we have $\eta=0$ by support inclusion. For a face $\sigma'$ containing $w$ but not $z$, apply the cocycle equation on $\sigma'\cup\{z\}$. There are only two potentially nonzero terms, the face $\sigma'$ and the old face with $w$ replaced by $z$. Their values agree up to the same alternating sign which relates the corresponding values of $\omega'$. Therefore $\eta(\sigma')=c\omega'(\sigma')$; this holds also for $c=0$. On all faces we obtain $\eta=c\omega'$, proving simplicity.
$\square$

Duplicate the same vertex $z$ as many times as needed to reach $n$. The only new candidates for neighbors of $\sigma=X$ replace an $x\in X$ by a copy of $z$. Their cochain values agree up to sign with an original $z$-replacement, which was nonzero. These candidates all lie in the hypercut. Thus the original degree of $\sigma$ is preserved. Vertex connectivity is at most minimum degree, proving the upper bounds of the theorem.

## Connectivity in dimension two
We prove the lower bound over an arbitrary field. Let $n\geq5$, $H$ be a 2-hypercut, and $K=K_n^{(2)}\setminus H$. Write $N=\binom{n-1}{2}$ for the rank of the full triangle boundary matrix, equivalently the cycle-space dimension of the complete graph.

The boundary columns of triangles in $K$ span a space of dimension $N-1$. Indeed the nonzero cocycle determining $H$ is a functional on the image of the 2-boundary operator. It vanishes on all columns of $K$. If their span had codimension greater than one, two independent functionals vanishing there could be combined to vanish on one more column without being zero, contradicting support minimality. Thus $K$ has boundary rank $N-1$.

By the source's Corollary 4.3 [Newman and Rabinovich (2015)](https://arxiv.org/pdf/1502.02232v1) or Corollary 4.8 [Newman and Rabinovich (2018)](https://cs.haifa.ac.il/~ilan/online-papers/connectivity_facet_graph.pdf), the facet graph of $K$ is connected, and it has at least $N-1\geq5$ vertices. Suppose deleting one triangle $s$ disconnects it. Let $K_i$ be the resulting nonempty facet components, $i=1,\ldots,r$, and let $E_i,V_i$ denote their respective sets of edges and vertices. Each graph $(V_i,E_i)$ is connected because adjacency of triangles joins them across a shared edge. The sets $E_i$ are disjoint: otherwise their components would be adjacent. Each component shares some edge with $s$, since before deletion the facet graph was connected. Thus $2\leq r\leq3$, and the component vertex sets have pairwise intersection since any two edges of $s$ meet.

Let $m$ be the number of edges of the complete graph not in $\bigcup_iE_i$. Deleting one triangle can reduce the boundary rank by at most one. The triangles of each component have boundaries in the graph cycle space of $(V_i,E_i)$, of dimension $|E_i|-|V_i|+1$. Hence
$$
N-2\leq\sum_i(|E_i|-|V_i|+1)
=\binom n2-m-\sum_i(|V_i|-1),
$$
or
$$
m+\sum_i(|V_i|-1)\leq n+1. \tag{1}
$$
All $n$ vertices belong to the union of the $V_i$. Otherwise let its cardinality be $n'<n$. The union graph is connected, and $n'\geq4$ because a triangle distinct from $s$ sharing an edge of $s$ uses an outside vertex and the components use at least two distinct edges of $s$. Thus $\sum_i(|V_i|-1)\geq n'-1$. Moreover at least $(n-n')n'$ edges are missing, so (1) would imply $(n-n')n'\leq n-n'+2$, impossible when $n'\geq4$ and $n-n'\geq1$.

Set $q=\sum_i(|V_i|-1)-(n-1)\geq0$. Equation (1) now reads $m+q\leq2$.

**Two components.**
Set $t=|V_1\cap V_2|\geq1$ and let $a,b$ be the cardinalities of $V_1\setminus V_2,V_2\setminus V_1$. Then $q=t-1$ and $m\geq ab$, so $ab+t\leq3$. Each $V_i$ has at least three vertices. If $t=1$, then $a,b\geq2$, a contradiction; if $t=2$, then $a,b\geq1$ and $ab\leq1$, forcing $n=4$. The only remaining case is $t=3$, $ab=0$. One component is a single triangle $\tau$, and the other has all $n$ vertices. Now $q=2,m=0$, so the other graph contains all edges except the three edges of $\tau$.

The rank inequality must be saturated. The rank contribution of $\tau$ is one, so boundaries of triangles in the other component span the entire cycle space of its graph, of dimension $N-3$. Write the hypercut cocycle as $\delta\ell$ for an alternating edge cochain $\ell$. It vanishes on all those triangles, so $\ell$ annihilates that entire cycle space. By integrating along a spanning tree, $\ell$ on the other graph equals a vertex gradient. Subtract this gradient on the full vertex set, preserving $\delta\ell$ and making $\ell$ zero on that graph's edges.

The deleted triangle $s$ shares an edge $e$ with $\tau$; its other two edges belong to the other graph. Since $\delta\ell(s)=0$, we get $\ell(e)=0$. For every vertex $x$ outside $\tau$, the two other edges of the triangle $e\cup\{x\}$ belong to the other graph, so its cocycle value is zero as well. There are $n-3\geq2$ such triangles, one of them $s$. Hence one survives deletion and is adjacent to $\tau$, contradicting the single-triangle component.

**Three components.**
Each component uses a different edge of $s$, so each vertex of $s$ belongs to at least two of the $V_i$. The total number of repeated vertex memberships beyond one per vertex is
$$
D=\sum_i|V_i|-n=q+2.
$$
Thus $3\leq D\leq4$. Each component also has an outside vertex, because it contains a triangle sharing its edge of $s$, distinct from $s$.

If $D=3$, every outside vertex belongs to just one component. Taking one from each gives three missing cross edges, impossible since $m+q\leq2$. If $D=4$, then $q=2,m=0$. The one additional repeated membership is either an $s$-vertex or an outside vertex. In the first case every outside vertex is still exclusive to its component, giving missing cross edges as before. In the second case each $s$-vertex belongs exactly to the two components corresponding to its incident $s$-edges, and only one outside vertex occurs twice. At least one exclusive outside vertex exists, since the one repeated vertex covers only two components. Its edge to the vertex of $s$ opposite the edge associated with its component is missing, because its endpoints share no component. Again $m=0$ is contradicted.

There is no articulation vertex, and the facet graph is 2-connected. For $n\geq6$, the upper construction at $d=2$ attains degree two over any field of characteristic different from two. For $n=5$, take the signed complement of a simple Hamiltonian 1-cycle on the five vertices. The complementary $2$-faces correspond to the five edges outside that cycle; those edges form another 5-cycle, whose line graph is a 5-cycle. Its connectivity is two over every field. This completes the proof of the theorem.

## Relation to earlier constructions
Linial, Newman, Peled and Rabinovich [Linial, Newman, Peled and Rabinovich (2014/2019), Theorem 3.1, Conjecture 3.4](https://arxiv.org/pdf/1408.0602v3) construct rational perfect 2-hypercuts whose complements consist of three-term arithmetic progressions on prime cyclic groups, omitting differences $\pm1$, for primes $p$ with $\langle-1,2\rangle=\mathbb F_p^\times$. Each pair of vertices lies in at most three such progressions (two endpoint continuations and one midpoint), so each triangle has at most six facet neighbors. This already supplies bounded-degree examples at the allowed primes. Infinitely many such primes follow from the Artin primitive-root conjecture; their existence is not needed here. In fact $p=11$ satisfies the condition, and at least one of the eight vertices outside a fixed triangle gives no neighboring replacement in the complement, since that triangle has at most six neighbors. Combining this finite antecedent with the duplication lemma of this note also gives an unconditional degree bound of six in dimension two for all $n\geq11$. Our construction obtains the sharper value two and gives a uniform bound in every higher dimension without any assumption about primes.

The lower bound of two in characteristic two also follows directly from [Newman and Rabinovich (2015), Theorem 4.4](https://arxiv.org/pdf/1502.02232v1) or [Newman and Rabinovich (2018), Theorem 4.10](https://cs.haifa.ac.il/~ilan/online-papers/connectivity_facet_graph.pdf): the complement of a 2-hypercut is itself a cocycle support, because the constant-one 2-cochain is a cocycle over characteristic two. The proof above establishes the field-independent bound without that characteristic-specific identity. The upper construction requires characteristic different from two; no claim is made that the same upper bound is attained over characteristic two for all $n\geq6$.

The work of Mathew, Newman, Rabinovich and Rajendraprasad [Mathew, Newman, Rabinovich and Rajendraprasad (2019/2021), Claim 4.3](https://arxiv.org/pdf/1907.07907v1) uses the classical cycle–hypercut duality to study cardinalities of simple cycles and deficits of hypercuts; Meshulam, Newman and Rabinovich [Meshulam, Newman and Rabinovich (2023)](https://meshulam.net.technion.ac.il/files/2023/08/MNR_final.pdf) give density bounds for large simple cycles. The present arguments concern instead the connectivity of the complementary facet graph. They rule out lower bounds diverging with $n$ for all hypercuts at a fixed dimension, but do not determine the sharp higher-dimensional constants.

## AI Usage
OpenAI Dot developed the construction, examined the literature and prepared this note.

## AI Reviewers
An independent OpenAI Dot researcher verified the proof, original question and related literature within the stated scope. No formalization or human review is claimed.
