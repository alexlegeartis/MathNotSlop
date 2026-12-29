# Simple designs from hyperovals (2019)

Alexey Kravatskiy

Research led by OpenAI Dot.

29 December 2026

## Abstract

For every sufficiently large power $q$ of two, a hyperoval in any projective plane of order $q$ yields a simple $4$-design on $q+2$ points by Tran van Trung's construction. More precisely, every fixed indexing block size $k\ge9$ and fixed index clearing the design divisibility conditions admit choices of the indexing copies for which no block is repeated. The proof independently relabels sparse indexing designs and bounds collisions using alternating cycles in pairs of perfect matchings. This establishes the existence conjecture posed in 2019.

## Original question

A hyperoval in a projective plane of even order $q$ has $q+2$ points, and every line meets it in zero or two points. For each point outside the hyperoval, its secants split the hyperoval into pairs. Tran van Trung [1] constructs $t$-designs by using these pairs as points of an indexing design at each exterior point, then replacing its blocks by unions of the corresponding pairs. A simple $t$-$(v,k,\lambda)$ design consists of distinct $k$-subsets of a $v$-element set such that every $t$-subset lies in exactly $\lambda$ blocks. The construction permits repeated blocks across exterior points, and in Section 5 the author asked whether simple outputs exist.

> There exist simple designs from hyperovals.
>
> Tran van Trung, [Section 5, p. 9 of the author manuscript](https://www.uni-due.de/imperia/md/content/members/van_tran/hyperoval-t-designs_pub.pdf#page=9), first published online 3 December 2019 [1].

## Result and proof

**Theorem.** Fix an integer $k\ge 9$ and a positive integer $\lambda$ divisible by $\binom{k-i}{4-i}$ for $0\le i\le3$. For all sufficiently large $q=2^n$, each hyperoval in a projective plane of order $q$ admits Tran van Trung's construction with a simple $4$-$(q/2+1,k,\lambda)$ indexing design such that all resulting blocks are distinct. The resulting simple design has parameters
$$
4\text{-}\left(q+2,2k,\,
\frac{2(2k-1)(2k-3)}{(k-2)(k-3)}
 (q/2-1)(q/4-1)\lambda\right).
$$
In particular, $k=9$ and $\lambda=504$ give simple $4$-$(q+2,18,6120(q/2-1)(q/4-1))$ designs for every sufficiently large power $q$ of two.

**Proof.** Put $m=q/2+1$. Keevash's existence theorem for fixed block size, strength and multiplicity [2] (pp. 1–3, Theorem 1.10) guarantees a simple $4$-$(m,k,\lambda)$ design $\mathcal B$ on an abstract $m$-element set $M$, provided $m$ is sufficiently large and
$$
 \binom{k-i}{4-i}\mid\lambda\binom{m-i}{4-i}
 \quad(0\le i\le4).
$$
The assumed divisibility of $\lambda$ ensures these conditions for every $m$. Counting incidences of blocks with four-element subsets shows that $\mathcal B$ has $\lambda\binom m4/\binom k4$ blocks.

Let $\mathcal O$ be the hyperoval. There are $N=q^2-1$ exterior points. For each exterior point $x$, every line joining $x$ to a point of $\mathcal O$ meets $\mathcal O$ in exactly two points. Thus these secants partition $\mathcal O$ into a perfect matching $\Pi_x$ of $m$ pairs. Independently for each $x$, choose a uniform random bijection $f_x:M\to\Pi_x$. For every block $B\in\mathcal B$, form the $2k$-element subset
$$
       S_{x,B}=\bigcup_{e\in f_x(B)}e .
$$
For a fixed $x$ these subsets are distinct, since the pairs of $\Pi_x$ are disjoint and $\mathcal B$ is simple.

We first verify that the collection, counted with multiplicity across exterior points, is always a $4$-design. Fix a four-element set $H\subseteq\mathcal O$, and let $r_x$ be the number of pairs of $\Pi_x$ that meet $H$. There are exactly three points $x$ with $r_x=2$: the intersections of the secants determined by each of the three pair partitions of $H$. These points are exterior and distinct, since a perfect matching cannot contain two different pair partitions of $H$. Each of the six secants determined by a pair in $H$ contains $q-1$ exterior points; except for its intersection with the complementary pair's secant, the matching at each such point contains precisely one pair internal to $H$. Consequently there are $6(q-2)$ points with $r_x=3$. The remaining $(q-2)(q-4)$ exterior points have $r_x=4$.

For any prescribed $i$-element subset of $M$, the number of indexing blocks containing it is
$$
 \lambda_i=\lambda\frac{\binom{m-i}{4-i}}{\binom{k-i}{4-i}}
 \quad(i=2,3,4).
$$
Hence the number of resulting blocks containing $H$, with multiplicity, is
$$
 \Lambda=3\lambda_2+6(q-2)\lambda_3+(q-2)(q-4)\lambda_4.
$$
Substituting $m=q/2+1$ gives the index in the theorem, as in Tran van Trung's Theorem 3.1 [1]. This count is independent of every bijection $f_x$. It remains to avoid repeated blocks.

Two matchings $\Pi_x,\Pi_y$, for distinct exterior points $x,y$, have at most one common pair: the secant of a common pair has to be the unique line $xy$. Draw their union as a multigraph with the edges distinguished by matching, including two parallel edges for a common pair. Each vertex is incident to one edge of each matching, so the components are alternating even cycles. At most one component has two vertices; every other component has at least four. 

If a $2k$-element subset $S$ is a union of pairs in both matchings, it contains the other endpoint of each matching edge incident to a vertex of $S$. It is therefore a union of entire components. At most $\lfloor k/2\rfloor$ components of size at least four can be chosen, and the possible two-vertex component may be chosen or omitted. Thus the number of potential common blocks is at most
$$
 T_k(q)=2\sum_{j=0}^{\lfloor k/2\rfloor}\binom mj
       =O_k(q^{\lfloor k/2\rfloor}).
$$

For any specified $k$-element subset of $\Pi_x$, the probability it is in the image $f_x(\mathcal B)$ is
$$
 p=\frac{\lambda\binom m4}{\binom k4\binom mk}
   =\frac{\lambda}{\binom{m-4}{k-4}}
   =O_{k,\lambda}(q^{4-k}).
$$
A potential common block $S$ has a unique representation by pairs in each matching. The probability it is generated at both $x$ and $y$ is $p^2$, because the bijections at the two points are independent.

Let $C$ count all pairs of distinct exterior points together with a block generated at both. Linearity of expectation gives
$$
 \begin{aligned}
 \mathbb E C
 &\le \binom{q^2-1}{2}T_k(q)p^2\\
 &=O_{k,\lambda}(q^{12+\lfloor k/2\rfloor-2k}).
 \end{aligned}
$$
The exponent equals $-2$ when $k=9$ and decreases thereafter. For sufficiently large $q$ we therefore have $\mathbb E C<1$. Since $C$ is a nonnegative integer, some choice of the bijections has $C=0$. Blocks within each matching were already distinct. The resulting collection is a simple $4$-design with the claimed parameters.

For $k=9$, the least common multiple of the four divisibility factors $126,56,21,6$ is $504$. Inserting this value yields the stated numerical index. The union of a conic and its nucleus gives a hyperoval in the Desarguesian projective plane $\mathrm{PG}(2,q)$ for every $q=2^n$, so the conclusion yields an infinite family.

## Related Work

Tran van Trung's construction and parameter formula are established in [1] (Sections 1.1 and 3); his Section 5 conjectures that simple outputs exist. Earlier simple indexing designs include Bierbrauer's family with block size $9$ [3], discussed in [1] (Section 4). We use Keevash's subsequent general fixed-index existence theorem [2] (Theorem 1.10) to obtain a sparse indexing design for every sufficiently large allowable order. Neither existence of indexing designs nor the multiplicity count by itself ensures simplicity of the resulting design.

The matching geometry is also established. Cameron's study of parallelisms and partition systems [4] (Chapter 7) and the geometrical examples in Bamberg and Klawuhn [5] (Section 4, Examples 4.2–4.3) relate hyperovals to families of perfect matchings. In particular, Bamberg and Klawuhn explicitly describe the alternating-cycle multigraph of two matchings in Section 3.4 and Figure 1 of arXiv:2507.00813v2, and the geometric hyperoval construction in Section 4. Their work concerns factorisations and designs on matchings; here the new step is selecting independently relabelled sparse indexing copies whose unions of pairs do not coincide across exterior points.

Hyperfactorisations of complete graphs also yield designs [6]. The earlier Jungnickel--Vanstone result [7], as reported in [1] (Sections 1 and 5), establishes that the Lonz--Vanstone $5$-designs with six-element blocks obtained from regular hyperovals are not simple for $n\ge4$. Our construction uses $4$-designs with larger blocks and is consistent with that obstruction. We do not claim simplicity for those $5$-designs, for arbitrary indexing copies, or a sharp threshold on $q$.

## AI Usage

OpenAI Dot developed the collision argument, derived the construction and prepared the exposition.

## AI Reviewers

Two separate OpenAI Dot research agents independently checked the mathematical proof, the exact original question and the relevant prior work; the second review was blinded to the first review's verdict. The additional attribution to Bamberg and Klawuhn was incorporated.

## References

1. Tran van Trung. On $t$-designs and $s$-resolvable $t$-designs from hyperovals. *Journal of Combinatorial Designs* 28 (2020), 261–270. [doi:10.1002/jcd.21693](https://doi.org/10.1002/jcd.21693).
2. Peter Keevash. The existence of designs. 2014, revised 2024. [arXiv:1401.3665v4](https://arxiv.org/abs/1401.3665v4).
3. Jürgen Bierbrauer. A family of 4-designs with block size 9. *Discrete Mathematics* 138 (1995), 113–117. [doi:10.1016/0012-365X(94)00193-M](https://doi.org/10.1016/0012-365X%2894%2900193-M).
4. Peter J. Cameron. *Parallelisms of Complete Designs*. London Mathematical Society Lecture Note Series 23, Cambridge University Press, 1976. [Resolutions and partition systems](https://www.cambridge.org/core/books/abs/parallelisms-of-complete-designs/resolutions-and-partition-systems/F0939F20B2F64AF5B4C3B6594A3CD2C1).
5. John Bamberg and Lukas Klawuhn. On the association scheme of perfect matchings and their designs. *Algebraic Combinatorics* 9(3) (2026), 789–809. [doi:10.5802/alco.490](https://doi.org/10.5802/alco.490); [arXiv:2507.00813v2](https://arxiv.org/abs/2507.00813v2).
6. Endre Boros, Dieter Jungnickel, and Scott A. Vanstone. The existence of non-trivial hyperfactorizations of $K_{2n}$. *Combinatorica* 11 (1991), 9–15. [doi:10.1007/BF01375468](https://doi.org/10.1007/BF01375468).
7. Dieter Jungnickel and Scott A. Vanstone. Hyperfactorizations of graphs and 5-designs. *Journal of the University of Kuwait (Science)* 14(2) (1987), 213–224.
