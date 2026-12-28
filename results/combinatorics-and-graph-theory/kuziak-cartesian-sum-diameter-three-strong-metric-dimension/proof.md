# The strong metric dimension of Cartesian sums of diameter three (2014)

We describe the strong resolving graph of a Cartesian sum of diameter three, the case left open by Kuziak in 2014 and by Kuziak, Yero and Rodríguez-Velázquez in 2015. The resulting exact strong metric dimension formula uses an auxiliary graph on one factor and clique numbers of induced products. In particular, adding an isolated vertex to the first factor increases the strong metric dimension by exactly the order of the other factor.

## Question and notation
In the conclusion of her thesis (2014, p. 108), Kuziak identified a case not covered by the results for strong metric dimension of Cartesian sums [@kuziak2014]. The question was repeated by Kuziak, Yero and Rodríguez-Velázquez (2015, preprint p. 12) [@kuziakyero2015]: one factor has an isolated vertex, the second has no isolated vertices and diameter greater than two. In the diameter-three regime of their Proposition 6(v), the first factor also contains an edge. Their Proposition 8 and the later Proposition 38 of [@kuziak2018] treat diameter two. We give an exact formula for the remaining diameter-three regime.

For finite simple graphs $G,H$, write $P=G\oplus H$ for the Cartesian sum, with vertex set $V(G)\times V(H)$ and adjacency $(u,b)\sim(x,y)$ if $u\sim x$ in $G$ or $b\sim y$ in $H$. Let $I$ be the nonempty set of isolated vertices of $G$ and let $K=V(G)\setminus I$, also nonempty. Assume $H$ has no isolated vertices and $D(H)>2$, allowing infinite distances between different components. The formula is symmetric under exchange of the factors.

A vertex strongly resolves a pair when a shortest path from that vertex to one member contains the other. The strong metric dimension $\dim_s(P)$ is the least cardinality of a set strongly resolving every pair. A vertex $a$ is maximally distant from $b$ if every neighbor of $a$ has distance at most $d(a,b)$ from $b$; a pair is mutually maximally distant when this holds in both directions. Let $R(P)$ have all vertices of $P$, with edges precisely the distinct mutually maximally distant pairs. By the vertex-cover characterization of Oellermann and Peters-Fransen [@oellermann2007], also Theorem 2 of [@kuziakyero2015],
$$
\dim_s(P)=|V(P)|-\alpha(R(P)),
$$
where $\alpha$ is the independence number. Including isolated vertices in $R(P)$ does not change its vertex-cover number.

## Exact formula
Write $N(b)$ for the open neighborhood of $b$ in $H$ and $B_2(b)=\{y:d_H(b,y)\le 2\}$. Define a graph $J$ on $V(H)$, with distinct $b,y$ adjacent if
$$
d_H(b,y)\ge3,\quad\text{or}\quad
d_H(b,y)=2,\quad N(b)\subseteq B_2(y),\quad N(y)\subseteq B_2(b).
$$
Here infinite distance is included in the first case. Define
$$
C_b=N(b)\cup\{y:N(y)\not\subseteq B_2(b)\},\qquad C(B)=\bigcap_{b\in B} C_b,
$$
with $C(\varnothing)=V(H)$. Let $\omega$ be clique number, with value zero for an empty vertex set. Then
$$
\boxed{\dim_s(G\oplus H)=|V(G)||V(H)|-
\max_{B\text{ independent in }J}
\left(|B|+\omega(G[K]\oplus H[C(B)])\right).}
$$
Here $G[K]$ and $H[C(B)]$ are induced subgraphs. In particular, for fixed $G[K]$ and $H$, adding a further isolated vertex to a positive number of isolated vertices in $G$ increases the strong metric dimension by exactly $|V(H)|$.

## Proof
The distance calculation is already implicit in Proposition 6(v) of [@kuziakyero2015]. For clarity, two distinct nonadjacent vertices $(u,b),(x,y)$ have distance two, except when $u,x\in I$ and $d_H(b,y)\ge3$, in which case they have distance three. Indeed, if $x$ is nonisolated, choose $z\in N_G(x)$ and $w\in N(b)$ to obtain a two-edge path through $(z,w)$. The reverse case is symmetric. If both first coordinates are isolated and $d_H(b,y)\le2$, a walk of length two through a common neighbor of $b,y$ works, including $b=y$ for distinct copies. When $d_H(b,y)\ge3$, there is no common neighbor; choosing $s\sim t$ in $G$, $w\in N(b)$ and $z\in N(y)$ gives the three-edge path
$$
(u,b),\ (s,w),\ (t,z),\ (x,y).
$$
Thus $P$ is connected of diameter three.

### Adjacent pairs
An adjacent pair is mutually maximally distant precisely when the two closed neighborhoods coincide. Such a pair does not occur in $P$. If $u\sim x$ in $G$, choose $h\ne b$ nonadjacent to $b$ in $H$, possible because $H$ has diameter greater than two. Then $(u,h)$ is adjacent to $(x,y)$ but not to $(u,b)$. If instead $b\sim y$ in $H$ and $u,x\in K$, choose an isolated $z$ in $G$; the vertex $(z,b)$ distinguishes the pair in the same way. If $b\sim y$ and $u\in I$, choose a nonisolated $z$ (distinct from $u$); again $(z,b)$ is adjacent to $(x,y)$ via its second coordinate, but not to $(u,b)$. If only $x$ is isolated, interchange the pair. These witnesses are distinct from both endpoints. Consequently $R(P)$ has no edges corresponding to adjacent vertices of $P$.

### Nonadjacent pairs
The distance table gives all remaining edges of $R(P)$.

- If $u,x\in K$, the distance is two. Every vertex of $P$ is at distance at most two from each endpoint, so the pair is mutually maximally distant.
- If $u,x\in I$ and $d_H(b,y)\ge3$, the distance equals the diameter, so the pair is mutually maximally distant. Otherwise the distance is two. The neighbors of $(u,b)$ are $V(G)\times N(b)$. A neighbor can be distance three from $(x,y)$ exactly when it has its first coordinate in $I$ and its second coordinate outside $B_2(y)$. Thus mutual maximal distance is equivalent to $N(b)\subseteq B_2(y)$ and $N(y)\subseteq B_2(b)$. This includes the case $b=y$ for distinct copies.
- If $u\in I$ and $x\in K$, the distance is two. The first endpoint is automatically maximally distant from the second. The neighbors of $(x,y)$ having isolated first coordinate are precisely $I\times N(y)$; all its other neighbors are at distance at most two from $(u,b)$. Thus the pair is mutually maximally distant exactly when $N(y)\subseteq B_2(b)$.


### Maximizing independent sets
The induced graph $R(P)[K\times V(H)]$ is the ordinary complement of $G[K]\oplus H$, by the first nonadjacent-pair case and absence of adjacent mutually maximally distant pairs. Hence an independent set there is exactly an ordinary clique in that product.

In the block $I\times V(H)$, the copies of any fixed second coordinate form a clique of $R(P)$. Two different such coordinate classes are joined completely precisely when their coordinates are adjacent in $J$. An independent set in this block therefore selects at most one copy of each coordinate, and its projection is an independent set $B$ of $J$. Conversely every such $B$ has a lift, since $I\ne\varnothing$.

The mixed-pair characterization shows that a nonisolated-row vertex $(x,y)$ can be appended beside an isolate-row vertex $(u,b)$ precisely when $b\sim y$ or $N(y)\not\subseteq B_2(b)$. This is $y\in C_b$ and is independent of the particular first coordinates. Thus for a fixed choice $B$, the nonisolated-row extension of maximum size has cardinality $\omega(G[K]\oplus H[C(B)])$. Maximizing over the independent sets $B$ gives exactly $\alpha(R(P))$, proving the formula and the isolate-addition consequence.

The ordinary clique number of an induced Cartesian sum is intentionally retained: it cannot in general be replaced by the product of the clique numbers of its factors. In particular, contrary to the product equality stated in Lemma 16 of [@kuziakyero2015], $C_5\oplus C_5$ has the clique $\{(i,2i\bmod 5):i=0,\ldots,4\}$ of size five, though both factor clique numbers equal two. For two distinct indices their difference is $\pm1$ or $\pm2$ modulo five; in the first case the first coordinate is adjacent, in the second the second coordinate is adjacent. The formula makes no polynomial-time claim.

## Example
Let $G=K_2\cup rK_1$ for $r\ge1$ and $H=P_4$ with successive vertices $1,2,3,4$. The graph $J$ has just edge $14$ and
$$
C_1=C_4=\{2,3\},\qquad C_2=\{1,3\},\qquad C_3=\{2,4\}.
$$
The clique number of $K_2\oplus H[C]$ equals $2\omega(H[C])$ since every edge between the two rows is present. For $B=\varnothing$ the maximized expression is four; a singleton endpoint gives five and a singleton internal vertex gives three. For every admissible two-element $B$ the intersection $C(B)$ has at most one element, giving value at most four, and admissible three-element sets have empty intersection. Therefore the maximum is five and
$$
\dim_s((K_2\cup rK_1)\oplus P_4)=4r+3.
$$

## AI Usage
OpenAI Dot derived the structural formula and tested the mutually maximally distant pair characterization on 685 qualifying small factor pairs. The proof does not depend on these tests.

## AI Reviewers
An independent OpenAI Dot reviewer checked the original thesis and preprint, the full proof, and relevant prior literature. No human or Lean review is claimed.
