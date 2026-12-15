# The Directed Equipartite Oberwolfach Problem with Uniform Cycle Lengths

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

We prove the uniform-cycle conjecture of Francetić and Šajna for complete symmetric equipartite digraphs. Their reduction and the earlier triangle theorem of Wang, Li and Tian leave the case in which the odd prime cycle length equals the size of a part. For primes at least seven, we develop short sequences of permutations over a prime field, allowing one independent set of part labels to remain fixed. A separate voltage construction handles length five. Small designs supply the local factors used to fill Kirkman frames.

## 1. Statement

Write $K^*_{n[m]}$ for the digraph with $n$ parts of size $m$, with both arcs between every pair of vertices in different parts and no arcs within a part. A directed $t$-cycle factor partitions the vertex set into directed cycles of length $t$. A factorization partitions the arc set into such factors.

**Theorem 1.** Let $m\ge1$ and $n,t\ge2$. The digraph $K^*_{n[m]}$ admits a directed $t$-cycle factorization if and only if $t\mid mn$, $t$ is even when $n=2$, and
$$
(m,n,t)\notin\{(1,6,3),(1,4,4),(1,6,6)\}.
$$

This is Conjecture 10.1 of Francetić and Šajna [1] in the nontrivial range of part counts and cycle lengths. Necessity is as in [1]: divisibility holds for each factor, the two-part host is bipartite, and the three exceptions are the exceptions for complete symmetric digraphs. By [1, §10], sufficiency reduces to $(m,n,t)=(t,2p,t)$ for odd primes $t$ and primes $p\ge5$, and $(m,n,t)=(m,6,3)$ for prime $m\ge41$. Wang, Li and Tian [2] already give the triangle criterion for all equal part sizes, covering the second case and $t=3$ in the first case. We prove that $K^*_{n[t]}$ admits a directed $t$-cycle factorization for every $n\ge3$ and every prime $t\ge5$.

For this last statement, [1, Theorem 1.5] already covers odd $n$, $4\mid n$, and $6\mid n$: if $t\mid n$ use the case $\gcd(n,t)\notin\{1,3\}$; otherwise use the parity or congruence cases. Thus it suffices to handle $n\in\{10,14,22\}$ and the remaining orders $n\ge26$ with $n\equiv2\pmod4$ and $n\not\equiv0\pmod6$.

## 2. An affine development

Let $G$ be a loopless digraph on a finite set $V$ of part labels. Write $G[t]$ for the digraph obtained by replacing each label by $t$ independent vertices, and each arc by all $t^2$ arcs in its direction between the two corresponding parts.

For each column $r$ choose a support $S_r\subset V$. A phase is a list of permutations $P_{r,j}:S_r\to S_r$ for which all the pairs $(u,P_{r,j}(u))$, as $r$ varies and $u\in S_r$, partition the arcs of $G$. A list of $b$ phases has identity return if the composition of the $b$ permutations in each column, in the order the phases are applied, is the identity on $S_r$. If $b\le t$ and $t-b$ is even, we can extend such a list to $t$ phases by appending a phase and its inverse repeatedly, provided $G$ is symmetric. The inverse of a phase also partitions the arcs in that case.

**Lemma 2 (Affine development).** Let $t$ be prime. Suppose $G$ has $t$ phases with identity return. Suppose its labels are partitioned into an independent set $W$ and moving labels, each of which has a slope $a_u\in\mathbb F_t^\times$, with $a_u\ne a_v$ whenever $u,v$ are moving labels joined by an arc. Then $G[t]$ is partitioned into directed $t$-cycle factors on the prescribed supports, with $t$ factors on the lift of each column support $S_r$.

**Proof.** At phase $j\in\mathbb F_t$ use the vertex $(u,f_u(j))$ of part $u$, where $f_u(j)=j$ for $u\in W$ and $f_u(j)=a_u j$ otherwise. Stage $j$ sends this vertex to $(P_{r,j}(u),f_{P_{r,j}(u)}(j+1))$. For a fixed column the levels partition its lifted support, since each $f_u$ is bijective. The permutation advances one level, so it cannot return sooner than $t$ steps. From level $0$ the return product is the identity by assumption. From any other level the return product is conjugate to that at level $0$, by the product of the earlier phase permutations. Thus every vertex returns after exactly $t$ steps.

Develop each such factor by every $c\in\mathbb F_t$, adding $c$ to all second coordinates of moving vertices and fixing vertices over $W$ pointwise. For a moving-to-moving base arc $u\to v$, translation orbits are indexed by the coordinate difference. The occurrence of $u\to v$ in phase $j$ has difference
$$
a_v(j+1)-a_u j=(a_v-a_u)j+a_v.
$$
These differences are distinct across the $t$ phases. For an arc between a fixed and a moving part, its orbit is indexed by the coordinate of its fixed endpoint, which is $j$ or $j+1$ and again covers every value once. There is no arc between two fixed parts. Each orbit has $t$ arcs; the unique phase representative and all its translates cover it exactly once. $\square$

For example, if directed triangles partition a symmetric digraph into factors on prescribed supports, use their permutations at $(t+3)/2$ phases and all their inverses at $(t-3)/2$ phases. This gives identity return. In a complete multipartite $G$ with at most $t$ groups, one group can be fixed and the moving slopes assigned one per group.

## 3. Local constructions and frame filling

For $a$ ordinary part labels $U$ and $h$ additional part labels $W$, an incomplete design here means a factorization of $(K^*_{a+h}-K^*_{h})[t]$ with $at$ full factors and $(h-1)t$ factors supported on $U[t]$. In the base graph the notation means that all arcs within $W$ have been deleted. This also means that $W$ is an independent set in the base graph and is available as the fixed set of Lemma 2.

**Lemma 3 (Local incomplete designs).** Such incomplete designs exist for $(a,h)=(3,2),(6,2),(6,4)$ and every prime $t\ge7$. The latter two exist also for $t=5$.

**Proof for $t\ge7$.** Use the phase tables in Appendix A and append inverse pairs if necessary. The first $a$ columns are permutations of the full label set $\{0,\ldots,a+h-1\}$ and the last $h-1$ columns are permutations of $\{0,\ldots,a-1\}$. Each phase partitions the arcs and each column has identity return, as the tables allow one to check by counting pairs and composing permutations. Lemma 2 applies with $W=\{a,\ldots,a+h-1\}$ fixed and slopes $1,\ldots,a$ on the ordinary labels. The $t=5$ part is proved in Section 4. $\square$

The frame we use on a partition $U_1,\ldots,U_u$ of the ordinary part labels partitions all arcs between groups into lifted factors, with precisely $|U_i|t$ factors omitting $U_i[t]$ and spanning all the other groups. Begin with this frame and adjoin a common set $W$ of new part labels. To fill a factor omitting $U_i[t]$, adjoin one full factor from the incomplete design on $(U_i\cup W)[t]$. If $K^*_{h[t]}$ itself has a factorization, combine the unused partial factors on all the separate $U_i[t]$ with those factors on $W[t]$. Alternatively, use a full factorization on $(U_i\cup W)[t]$ for a single group $U_i$: after the frame filling, it has $(h-1)t$ full factors left, which are combined with the unused partial factors of the other groups. In either construction the frame accounts for arcs between ordinary groups, the local designs for all remaining arcs touching ordinary labels, and the single full local design or the factorization on $W[t]$ for the arcs among the common parts. For $h=1$ there are no such arcs and no leftover factors.

**Orders $n\ge26$.** Put $h=2$ for $n\equiv2\pmod6$ and $h=4$ for $n\equiv4\pmod6$. Then $n-h=6u$ with $u\ge4$. Stinson [3, Theorem 4.5] provides a Kirkman frame of type $6^u$: its triangles partition the edges between the groups of size six, and are resolved into three classes omitting each group. For each undirected base triangle, the symmetric digraph on its three $t$-vertex parts admits a directed $t$-cycle factorization by [1, Corollary 3.2]. It has $2t$ factors. Combining equal indices across the triangles of each class gives the required $6t$ lifted factors omitting each group. Fill with Lemma 3. For $h=2$ use the known full design $K^*_{8[t]}$ for one group [1, Lemma 6.4]. For $h=4$ use $K^*_{4[t]}$ on the common parts [1, Lemma 6.3]. This is the frame-filling pattern used in the undirected multigraph setting by Liu and Lick [4, Theorem 2.8], with different local designs here.

**Order $n=10$.** Adjoin a factorization of $K^*_{4[t]}$ to the incomplete $(a,h)=(6,4)$ design: combine its $3t$ factors with the $3t$ partial factors of the incomplete design.

**Order $n=14$, $t\ge7$.** The oriented faces of a tetrahedron, oriented as an oriented boundary, give four directed triangles, one omitting each group label, and use both arcs between any two labels exactly once. Replace each label by three ordinary part labels. For any oriented base triangle, use shifts $r=0,1,2$ on the second coordinates in $\mathbb Z_3$ at each of its three edges; each shift gives a triangle factor because $3r=0$. These factors give a directed triangle frame of type $3^4$. Apply Lemma 2 to the frame with one slope per group and identity return obtained from phases of triangles and their inverses. It yields $3t$ lifted factors omitting each group. Use two common parts, the incomplete $(3,2)$ design and one full $K^*_{5[t]}$ factorization (which exists by [1, Corollary 3.2]).

**Order $n=22$.** Appendix A gives a directed triangle frame of type $3^7$. For $t\ge7$ apply Lemma 2 to it, with one group fixed and six moving slopes; for $t=5$ use the voltage lift of Section 4. The result in either case is a lifted frame with $3t$ factors omitting each group. Add one common part and fill with $K^*_{4[t]}$.

## 4. The pentagon case

Let $G$ be symmetric and let its arcs be partitioned into factors of directed triangles and pentagons, possibly on prescribed supports. For each base arc assign a value $\delta(u,v)\in\mathbb F_5$ with $\delta(v,u)=-\delta(u,v)$. Give the occurrence of $u\to v$ all forward arcs $(u,x)\to(v,y)$ with $y-x\ne\delta(u,v)$, and also give it the backward arcs $(v,y)\to(u,x)$ with $y-x=\delta(u,v)$. The opposite occurrence in the base receives the complementary arcs between the two parts.

For a directed pentagon with sum of voltages zero, translate the coordinates at its vertices to reduce all the differences $\delta$ to zero. The backward zero-difference matchings yield one pentagon factor. For each $d\in\mathbb F_5^\times$, the forward matchings of constant difference $d$ give another: a walk returns after five steps since $5d=0$.

For a directed triangle with nonzero sum of voltages, its local digraph is isomorphic to the one with constant exceptional difference $-1$. In fact, set $\alpha=-(\sum\delta)/3$. In the model with exceptional difference $-1$, replace coordinates at $u$ by $\alpha x+\beta_u$. Choose $\beta_v-\beta_u=\delta(u,v)+\alpha$ along each edge. The equations sum to zero around the triangle, so they are consistent, and the exceptional differences become precisely the desired ones. The model has the five explicit pentagon factors in Appendix B. Thus each base factor yields five pentagon factors on the same lifted support.

To choose voltages, form a dual multigraph with one vertex per base cycle and one edge joining the cycles containing opposite arcs over each unordered edge. Orient dual edges arbitrarily. The sums of voltages around base cycles are the signed divergences of the dual edge assignments, with a choice of signs on its edges. On each connected component the attainable divergences are exactly the functions with sum zero: assign the values on a spanning tree by successively eliminating its leaves. If no dual component contains exactly one triangle, prescribe zero at all pentagons and nonzero values summing to zero among the triangles of each component. Use pairs $1,-1$, and when the number is odd and at least three, use one triple $1,1,-2$ and then pairs.

The two incomplete bases in Appendix B meet this condition, and their full and partial support counts become those of Lemma 3 after the lift. The frame at order $22$ meets the condition as well: all its nodes are triangles, and every node has a distinct neighbor from an opposite arc. This proves all the pentagon cases used in Section 3.

For $n=14,t=5$, use the separate starter in Appendix B on the ordinary vertices $\mathbb Z_{65}$. Partition them into thirteen parts according to residue modulo $13$ and add one part of five new vertices. The starter consists of five disjoint directed paths on four vertices and nine disjoint directed pentagons, covering $\mathbb Z_{65}$. The differences along its arcs are exactly the residues not divisible by $13$, each once. Close the five paths separately by the five new vertices. Develop this factor by translations of $\mathbb Z_{65}$ fixing the new vertices: each ordinary arc has a unique representative by difference, and each arc incident with a new vertex has a unique representative by its direction and that vertex. Thus the $65$ developed factors give the desired factorization. This completes the proof of Theorem 1. $\square$

## Appendix A. Phase tables and the frame on 21 labels

In these tables each string lists the images of $0,1,\ldots$ in a column permutation. Rows are applied from top to bottom. The checks use exact integers; [verify.py](verify.py) also develops the tables explicitly at $t=7,11,13$.

For $(a,h)=(3,2)$, use the following five phases:

~~~text
23401 34120 40312   120
23401 34120 40312   120
23401 34120 40312   120
23410 34102 40321   120
32401 14320 43012   201
~~~

For $(a,h)=(6,2)$, use these three phases:

~~~text
32576401 63127045 54713620 76051234 40365712 27640153   154023
20461735 34670251 47526103 65713024 53107642 76352410   120453
75641302 64752031 50427613 36170425 27563140 12306754   430152
~~~

For $(a,h)=(6,4)$, use the same six full columns at every phase:

~~~text
2487693150 3576982041 6940875312 9851764203 8769021534 7698130425
~~~

Their cycle lengths are five. The three partial columns are:

~~~text
103254 420531 531420
123450 430521 501234
430521 501234 123450
501234 123450 430521
521430 130524 403251
~~~

For the directed frame of type $3^7$, use labels $(i,j)\in\mathbb Z_7\times\mathbb Z_3$, grouped by $i$. The following six directed triangles partition the complement of the group $i=0$, and their directed differences are all eighteen pairs $(d,e)$ with $d\ne0$ exactly once. Developing by the twenty-one translations yields the frame, with three classes omitting each group.

~~~text
10 20 31    11 51 40    21 60 41
12 32 61    22 50 62    30 52 42
~~~

Here each string $ij$ means the label $(i,j)$, and each displayed triple is taken in cyclic order.

## Appendix B. Pentagon certificates

**Triangle model.** In the model with constant exceptional difference $-1$, write $ij$ for coordinate $j$ in part $i$. Each row gives a pentagon factor, with its three cycles separated by bars.

~~~text
00 12 03 11 22 | 01 13 21 04 20 | 02 10 23 14 24
00 11 21 03 14 | 01 22 04 12 23 | 02 13 24 10 20
00 10 21 02 23 | 01 12 20 11 24 | 03 13 04 14 22
00 13 20 03 24 | 02 14 21 12 22 | 01 11 23 04 10
00 21 01 14 20 | 03 10 22 13 23 | 02 12 24 04 11
~~~

**Incomplete base on eight labels.** The first row is partial. Develop the second row by every shift of labels $0,\ldots,5$ modulo six, fixing $6,7$. The dual has one connected component with eight triangles and six pentagons.

~~~text
0 4 2 | 1 5 3
0 1 4 | 2 7 5 6 3
~~~

**Incomplete base on ten labels.** The first three rows are partial. Develop each of the last two rows by shifts $0,2,4$ of $0,\ldots,5$ modulo six, fixing $6,7,8,9$. The two dual components have zero and six triangles, respectively.

~~~text
0 1 2 | 3 5 4
1 3 2 | 4 5 0
2 3 4 | 5 1 0
0 2 8 5 9 | 1 4 6 3 7
0 3 6 2 7 | 1 5 8 4 9
~~~

**Starter on fourteen parts.** The first five rows are paths. The other nine rows are directed cycles.

~~~text
33 43 62 6
29 5 45 22
35 57 20 4
30 42 10 41
48 64 36 37
1 25 23 38 58
16 18 8 0 47
12 26 9 15 60
54 59 50 39 3
27 24 17 53 31
61 21 28 46 11
55 49 52 56 44
2 34 7 51 32
13 40 63 19 14
~~~

## AI Usage

OpenAI Dot was used to develop the two lifts, construct the finite designs, implement their exact verification and prepare the exposition.

## References

1. N. Francetić and M. Šajna, [On the directed Oberwolfach problem for complete symmetric equipartite digraphs and uniform-length cycles](https://doi.org/10.1002/jcd.21913), *Journal of Combinatorial Designs* **31** (2023), 604–641. [Preprint](https://arxiv.org/abs/2303.04308).
2. L. Wang, Y. Li, and Z. Tian, [The spectrum of resolvable holey Mendelsohn triple systems and holey Mendelsohn frames with block size three](https://doi.org/10.1016/j.disc.2021.112596), *Discrete Mathematics* **344** (2021), 112596.
3. D. R. Stinson, [Frames for Kirkman triple systems](https://doi.org/10.1016/0012-365X(87)90060-4), *Discrete Mathematics* **65** (1987), 289–300.
4. J. Liu and D. R. Lick, [On $\lambda$-fold equipartite Oberwolfach problem with uniform table sizes](https://doi.org/10.1007/s00026-003-0188-9), *Annals of Combinatorics* **7** (2003), 315–323.
