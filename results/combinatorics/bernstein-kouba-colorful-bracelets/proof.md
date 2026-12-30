# Colorful bracelet enumeration with arbitrary palettes (2019)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

We give a finite formula for the number of cyclically proper colorings with at most $c$ colors, taken modulo rotations, reflections and simultaneous permutations of the colors. The formula sums over the integer partitions of $c$ and the divisors of the length. It evaluates the bracelet count for every $c\ge4$, the bracelet part of the 2019 question of Bernstein and Kouba. The necklace count was already computed for arbitrary $c$ by Howroyd; finite four-color bracelet counts were given earlier by Lundow and Markström.

## Original question

A colorful cyclic word of length $n$ on a palette $C$ of $c$ colors is a map $f:\mathbb Z/n\mathbb Z\to C$ satisfying $f(i)\ne f(i+1)$ for every $i$. Not every color need occur. Two such words define the same colorful necklace when one is obtained from the other by a rotation and a simultaneous permutation of the colors. Allowing reflections as well gives colorful bracelets. Write $K(n,c)$ and $B(n,c)$ for the corresponding numbers of classes. This is the general-palette form of Definition 2.1 and the product group actions in Bernstein and Kouba [1].

> An open problem is to count non-equivalent colorful necklaces and colorful bracelets in $n$ beads with $c\ge4$ colors.
>
> Dennis S. Bernstein and Omran Kouba, [Section 7, p. 18 (arXiv)](https://arxiv.org/pdf/1901.10703v2#page=18), *Counting colorful necklaces and bracelets in three colors* [1].

Howroyd's 2019 enumeration [2] already answers the necklace part. We evaluate the bracelet count by obtaining the fixed-word numbers for every color-permutation cycle type and every positional reflection. Thus the new scope here is a general explicit formula for bracelets, not the general orbit-enumeration framework or a first computation of individual counts.

## Counting formula

For an integer partition $\lambda\vdash c$, let $m_j=m_j(\lambda)$ be its number of parts of size $j$, and set
$$
 z_\lambda=\prod_{j\ge1}j^{m_j}m_j!,\qquad
 r=m_1,\qquad q_L=\sum_{j\mid L} j m_j.
$$
Write $q=q_2=r+2m_2$ and $s=q-r=2m_2$ in the reflection terms. For every integer $h\ge0$, define
$$
 D_h(q)=\sum_{j=1}^h\binom hj(-1)^{h-j}q^{j-1},
 \qquad D_0(q)=0.
$$
When $q>0$, this is $((q-1)^h-(-1)^h)/q$. The polynomial convention makes the formula valid even when $q=0$. A power with exponent zero is interpreted as $1$.

Set
$$
 R_\lambda(n)=\sum_{L\mid n}\varphi(L)
       \big[(q_L-1)^{n/L}+(-1)^{n/L}(r-1)\big],
$$
where $\varphi$ is Euler's totient function, and put
$$
 H_\lambda(2m+1)=rsD_m(q)\qquad(m\ge0),
$$
$$
 H_\lambda(2m)=\frac12\big[
 r^2D_m(q)+(-1)^m r+
 s^2D_{m-1}(q)+(-1)^{m-1}s
 \big]\qquad(m\ge1).
$$

**Theorem.**
For every pair of positive integers $n,c$,
$$
\begin{gathered}
 \boxed{K(n,c)=\frac1n\sum_{\lambda\vdash c}
               \frac{R_\lambda(n)}{z_\lambda}},\\[4pt]
 \boxed{B(n,c)=\frac12 K(n,c)+
               \frac12\sum_{\lambda\vdash c}
               \frac{H_\lambda(n)}{z_\lambda}}.
\end{gathered}\tag{1}
$$
In particular the bracelet formula evaluates the count for the entire range $c\ge4$ of the question.

The sums require no enumeration of the words, partitions of the positions, or tests of orbit membership. For exactly $c$ colors rather than at most $c$, take the difference $B(n,c)-B(n,c-1)$, with $B(n,0)=0$, and similarly for necklaces. Both counts stabilize when $c\ge n$: relabeling identifies words exactly according to their equal-color partitions, and at most $n$ colors can occur.

### Proof
For a color permutation $\sigma\in S_c$ and a positional symmetry $t$, a fixed word satisfies
$$
 f(ti)=\sigma f(i).
$$
We calculate the number of such words that are colorful.

### Rotations.
Let $t:i\mapsto i+k$, put $d=\gcd(n,k)$ (with $d=n$ for the identity), and $L=n/d$, the order of the rotation. Applying the fixed-word equation $L$ times shows that only colors in $U=\operatorname{Fix}(\sigma^L)$ can occur. For a nonidentity rotation write $k=da$, where $\gcd(a,L)=1$, and select $u$ with $au\equiv1\pmod L$. On $U$, let $\tau=\sigma^u$. Then $f(i+d)=\tau f(i)$. Since $u$ is coprime to $L$, the fixed points of $\tau$ on $U$ are precisely those of $\sigma$, by Bézout's identity. Their number is $r$.

Conversely, we can prescribe $x_i=f(i)\in U$ for $0\le i<d$, and extend by
$$
 f(i+bd)=\tau^b x_i\qquad(0\le b<L).
$$
The extension is well-defined and fixed by $(\sigma,t)$, because $\tau^L$ is the identity and $\tau^a=\sigma$ on $U$. For the identity rotation, $L=1$, take $U=\operatorname{Fix}(\sigma)$ and $\tau$ the identity; then the same description holds.

The colorful condition on the extended word is equivalent to
$$
 x_0\ne x_1,\quad x_1\ne x_2,\ \ldots,\
 x_{d-2}\ne x_{d-1},\quad x_{d-1}\ne\tau x_0.
$$
Every other edge inequality is a permutation of one of these, including the final cyclic edge. When $d=1$, the condition says that the single chosen color is moved by $\tau$.

For $q_L=|U|>0$, let $A=J-I$ be the $q_L\times q_L$ matrix with ones off the diagonal and zeros on it. The fixed-word count is
$$
 \sum_{x\in U}(A^d)_{x,\tau x}.
$$
The constant subspace and its sum-zero complement have eigenvalues $q_L-1$ and $-1$, respectively. Thus
$$
 A^d=(q_L-1)^d\,J/q_L+(-1)^d(I-J/q_L).
$$
Summing the indicated entries gives
$$
 (q_L-1)^d+(-1)^d(r-1).\tag{2}
$$
For an empty palette there are no choices, and the same expression is zero since $q_L=r=0$. If $q_L=1$, the count is also zero, as is (2). There are $\varphi(L)$ rotations of order $L$, so their total over all rotations is $R_\lambda(n)$ for a color permutation of cycle type $\lambda$.

### Reflections.
The square of a reflection is the identity. Therefore all colors used belong to $U=\operatorname{Fix}(\sigma^2)$, on which $\sigma$ is an involution. Let $F=\operatorname{Fix}(\sigma)$, of size $r$, and $M=U\setminus F$, of size $s$. A positional vertex fixed by the reflection must receive a color in $F$. If the reflection exchanges the endpoints of an edge, they receive $a,\sigma a$, so the representative color must lie in $M$.

For $n=2m+1$, use the reflection $i\mapsto-i$. It fixes vertex $0$ and exchanges the adjacent vertices $m,m+1$. Its fundamental path $0,1,\ldots,m$ has $m$ edges: the first endpoint belongs to $F$ and the last to $M$, with unequal adjacent colors along the path. The rest of the word is determined by the reflection, and gives no further inequalities. Its fixed count is $\mathbf 1_F^TA^m\mathbf 1_M$, where now $A=J-I$ on the $q$-color palette $U$. All odd-length reflections have this type. For $n=1$, the single position is adjacent to itself, and the endpoint restrictions are incompatible, yielding zero.

For $n=2m$, the reflection $i\mapsto-i$ fixes $0$ and $m$. Its fundamental path $0,1,\ldots,m$ has both endpoints in $F$ and $m$ edges. The count is $\mathbf 1_F^TA^m\mathbf 1_F$. The $m$ vertex-axis reflections have this type.

The other $m$ reflections have the type $i\mapsto-1-i$, exchanging the endpoints of the edges $(-1,0)$ and $(m-1,m)$. The path $0,1,\ldots,m-1$ has $m-1$ edges and both endpoints in $M$. Its count is $\mathbf 1_M^TA^{m-1}\mathbf 1_M$. In each case the reflected edges produce the same inequalities after applying $\sigma$. For $n=2$, the edge-axis path has just one vertex, so its count is $s$; the vertex-axis count is $r(r-1)$, as required.

For any $P,Q\subseteq U$ and integer $h\ge0$, the same matrix identity yields
$$
 \mathbf 1_P^TA^h\mathbf 1_Q
 =|P|\,|Q|D_h(q)+(-1)^h|P\cap Q|.\tag{3}
$$
For $q=0$, both endpoint sets are empty and both sides are zero. Since $F\cap M=\varnothing$, the odd contribution is $rsD_m(q)$. The two even contributions are respectively $r^2D_m(q)+(-1)^mr$ and $s^2D_{m-1}(q)+(-1)^{m-1}s$. This gives $H_\lambda(n)$, the fixed count averaged over all $n$ positional reflections.

### Burnside's lemma.
There are $c!/z_\lambda$ color permutations of cycle type $\lambda$. Burnside's lemma for the groups $S_c\times C_n$ and $S_c\times D_n$ gives the two expressions in (1) by averaging the rotation and reflection counts. For $n=1,2$, we may use the abstract dihedral group of order $2n$ with its possibly nonfaithful natural action; the average is unchanged by passing to the faithful quotient, since each element of the quotient has the same number of preimages. For $n=1$, both counts are zero, and for $n=2,c\ge2$ both are one.

This completes the proof. $\square$

## The prior necklace enumeration

Howroyd's OEIS A327396 [2], dated October 4, 2019, and its October 9 generating-series calculation count exactly the necklace structures with prescribed length and number of colors, with the cyclic adjacency restriction and color relabeling. Partial row sums give the at-most-$c$ count $K(n,c)$. For completeness, the rotation formula in (1) has the same generating-series form. Put
$$
 F_L(x,y)=\exp\left(-x+\sum_{j\mid L}
                \frac{y^j(e^{jx}-1)}j\right).
$$
The mean number of fixed colors of a uniformly random element of $S_c$ is one when $c\ge1$. Averaging (2), with $d=n/L$, thus gives
$$
 K(n,c)=\frac1n\sum_{L\mid n}\varphi(L)\,
 \left[d!\,[x^dy^c]\,\frac{F_L(x,y)}{1-y}\right].\tag{4}
$$
Indeed, the exponential cycle-index weights $1/z_\lambda$ give the factor
$\exp(\sum_{j\ge1}y^j/j)=(1-y)^{-1}$, multiplied by $e^{-x}$ and the exponential corrections $e^{jx}-1$ for colors in cycles of lengths dividing $L$. For $c=0$, the correct necklace count is $0$; the displayed coefficient expression instead contains $(-1)^d$ at each divisor term before averaging. Consequently, taking exact-color differences replaces the generating function for those differences, at degrees $x^d$, $d>0$, by
$$
 F_L(x,y)+(y-1)e^{-x},
$$
the series used for A327396 (up to an irrelevant constant in $x$). This recovers the earlier necklace enumeration, not a second new result.

## Related work and examples

The product action and Burnside calculation for three colors are already in Bernstein and Kouba [1]. The connection to graph colorings under simultaneous graph automorphisms and color permutations is older. In particular, Lundow and Markström [3, Corollary 3.5 and Section 4] use the orbit partition of $\operatorname{Aut}(G)\times\operatorname{Aut}(H)$ to compress transfer matrices for homomorphisms $G\to H$. For $G=C_n$ and $H=K_4$, the number of orbits is exactly $B(n,4)$. Their Table 1 (Cycle, $N_3$) gives the following values:
$$
\begin{array}{c|rrrrrrrrr}
n&3&4&5&6&7&8&9&10&11\\ \hline
B(n,4)&1&3&2&9&10&34&57&169&366
\end{array}
$$
These agree with (1) and were known before the Bernstein–Kouba question. Lundow and Markström use enumeration of the colorings to obtain the orbit partitions; their result does not give the evaluated all-$(n,c)$ reflection sum above. The more general graph-coloring problem was discussed by Cameron [4]. Hartman [5, Chapter 6] describes the same relabeling–automorphism equivalence on graph colorings and counts it by enumerating canonical representatives and then checking graph-automorphism equivalence. No general arbitrary-graph enumeration formula is claimed here.

One must distinguish the two symmetries from the adjacency restriction. OEIS A152176 [6] and Riedel's July 2021 calculation [7] count bracelet structures with interchangeable color labels without requiring unequal adjacent beads. Riedel's April 2020 proper-bracelet count [8] instead keeps the color labels fixed. Bianconi and Brugnoli [9] count necklaces with specified numbers of transitions under the action of the cyclic group. Zagaglia Salvi's 1999 paper [10] is cited in connection with cyclic and dihedral compositions and ordinary labeled-color bracelet counts; we do not infer its full scope from those citations.

For unrestricted palette size, the values $B(n,n)$ for $n=1,\ldots,10$ are
$$
0,1,1,3,3,12,20,81,238,1079.
$$
These also occur in the zero-singleton column of Piesk's OEIS triangle A211358 [11], which counts set partitions up to rotations and reflections by the number of singleton blocks. The ordinary (before quotienting by positional symmetries) singleton-free and cyclic-adjacency-free partition counts are known to agree; Bui [12] gives a refinement-compatible bijection for those ordinary partitions. The displayed numerical agreement does not by itself prove a dihedral equidistribution, and the singleton statistic does not prescribe a bound on the number of colors. Our explicit formula is for the finite palette with the adjacency restriction.

## AI Usage

OpenAI Dot developed the cycle-type fixed-word calculation and the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the mathematical argument, the exact source formulation, and the related literature. The review identified the earlier four-color bracelet counts and the additional enumerative context; these attributions have been incorporated. This review is not a Lean formalization or human peer review.

## References

1. Dennis S. Bernstein and Omran Kouba. Counting colorful necklaces and bracelets in three colors. *Aequationes Mathematicae* 93(6):1183–1202, 2019. [doi:10.1007/s00010-019-00645-w](https://doi.org/10.1007/s00010-019-00645-w); [arXiv:1901.10703v2](https://arxiv.org/abs/1901.10703v2).
2. Andrew Howroyd. [A327396: Necklace structures with exactly $k$ colors and no equal adjacent beads](https://oeis.org/A327396). *The On-Line Encyclopedia of Integer Sequences*, October 4, 2019, with calculation dated October 9. Row sums: [A328150](https://oeis.org/A328150).
3. Per Håkan Lundow and Klas Markström. Exact and approximate compression of transfer matrices for graph homomorphisms. *LMS Journal of Computation and Mathematics* 11:1–14, 2008. [doi:10.1112/S1461157000000498](https://doi.org/10.1112/S1461157000000498).
4. Peter J. Cameron. [Counting graph colourings](https://webspace.maths.qmul.ac.uk/p.j.cameron/csgnotes/countcols.pdf). Combinatorics Study Group, June 1, 2012.
5. Jan Hartman. [Coloring of Platonic and Archimedean solids](https://dspace.cuni.cz/bitstream/handle/20.500.11956/200811/130423076.pdf?sequence=1). Bachelor's thesis, Charles University, Prague, 2025.
6. Vladeta Jovovic. [A152176: Partitions up to rotations and reflections by number of blocks](https://oeis.org/A152176). *The On-Line Encyclopedia of Integer Sequences*, 2008; contributions by Andrew Howroyd (2017–2019) and Robert A. Russell (2018).
7. Marko Riedel. [Answer to: Using Burnside's lemma to calculate a smaller subset of unique, color-agnostic bracelets](https://math.stackexchange.com/questions/4191361/). Mathematics Stack Exchange, July 2021.
8. Marko Riedel. [Answer to: Count of bracelets with no adjacent colours the same](https://math.stackexchange.com/questions/3633494/). Mathematics Stack Exchange, 2020.
9. Francesco Bianconi and Emanuele Brugnoli. Enumerating necklaces with transitions. *Bulletin of the Australian Mathematical Society* 105(1):1–11, 2022. [doi:10.1017/S0004972721000307](https://doi.org/10.1017/S0004972721000307).
10. Norma Zagaglia Salvi. [Ordered partitions and colourings of cycles and necklaces](https://hdl.handle.net/11311/517803). *Bulletin of the Institute of Combinatorics and its Applications* 27:37–40, 1999.
11. Tilman Piesk. [A211358: Partitions up to rotation and reflection by number of singleton blocks](https://oeis.org/A211358). *The On-Line Encyclopedia of Integer Sequences*, April 12, 2012.
12. Vuong Bui. An optimal refinement-compatible bijection between singleton-free partitions and partitions without cyclic adjacencies. [arXiv:2608.00479v1](https://arxiv.org/abs/2608.00479v1), 2026.
