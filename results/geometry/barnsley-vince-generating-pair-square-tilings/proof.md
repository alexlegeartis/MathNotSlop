# Self-similar square tilings outside the generating-pair method (2016)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

The generating-pair method of Barnsley and Vince does not produce every self-similar polygonal tiling, even when there are only two tile sizes. An arithmetic obstruction rules out a rational nonintegral ratio of side lengths. We construct both a periodic example and a primitive, translationally repetitive, nonperiodic square tiling with side lengths 2 and 3. More generally, every finite collection of rationally commensurable square sizes containing at least two sizes occurs in such a nonperiodic tiling.

## Original question

Barnsley and Vince define a self-similar polygonal tiling as a tiling by pairwise similar polygons with finitely many congruence classes, which is quasiperiodic and for which there is an expanding similitude $\Phi$ such that $\Phi(C)$ is a union of tiles for every tile $C$. Here quasiperiodicity means that every finite disk-shaped patch recurs, up to congruence, in every sufficiently large disk. Periodic tilings are allowed by this definition.

Their construction uses a single polygon $P$ dissected into finitely many similar copies $f_i(P)$, with contraction ratios $s^{a_i}$, where $0<s<1$ and the $a_i$ are positive integers. The subsequent generating-pair construction uses integer powers of the same $s$.

Question 8.1 of the 2016 preprint asks:

> Can every self-similar polygonal tiling be obtained by the generating pair method of Definition 4.2?

[Michael Barnsley and Andrew Vince, *Self-Similar Polygonal Tiling*, arXiv:1611.02218v1, §8, Question 8.1, p. 17](https://arxiv.org/pdf/1611.02218v1#page=17); [journal-format author manuscript, §7, Question 1, p. 15](https://people.clas.ufl.edu/avince/files/SSPfinal.pdf#page=15).

We give a negative answer. The journal-format author manuscript poses the same question as Question 1, with Definition 3 in place of Definition 4.2. The obstruction concerns the generating-pair construction itself, even up to a global similarity; it is not an obstruction to more general substitution or graph-directed constructions.

## Arithmetic obstruction and a periodic example

Taking areas in the generating-pair dissection gives the identity from [1, (4.2)]
$$
\sum_i s^{2a_i}=1.
$$
Write $\lambda=s^{-1}>1$ and $M=\max_i a_i$. Multiplying by $\lambda^{2M}$ gives
$$
\lambda^{2M}-\sum_i\lambda^{2(M-a_i)}=0.
$$
Every exponent in the sum is strictly less than $2M$, so this is a monic polynomial with integer coefficients. Hence $\lambda$ is an algebraic integer. Every tile in the generating-pair construction has linear size equal to the size of $P$ multiplied by an integer power of $s$. Thus the ratio of a larger tile size to a smaller one is a nonnegative integer power of $\lambda$, and is an algebraic integer. If such a ratio is rational, it must be an integer. In particular, a square tiling with sizes 2 and 3 is impossible in this method.

For a simple periodic counterexample, partition the plane into the squares
$$
6z+[0,6]^2,\qquad z\in\mathbb Z^2.
$$
Subdivide a square into nine squares of side 2 if the sum of the coordinates of $z$ is even, and into four squares of side 3 otherwise. This is a periodic tiling, with translation periods $(12,0)$ and $(0,12)$, so it is quasiperiodic. Every tile has integer-coordinate corners. Its image under the dilation $x\mapsto 6x$ is therefore a square bounded by lines of the $6$-grid, exactly a union of whole grid squares and hence of tiles. The tiling satisfies the original definition of self-similarity and has the forbidden ratio $3/2$.

## A nonperiodic counterexample

**Theorem 1.** There exists a primitive, translationally repetitive, nonperiodic self-similar tiling of the plane by axis-parallel squares of side lengths exactly 2 and 3. It cannot be obtained, even up to a global similarity, by the generating-pair method.

**Proof.** We strengthen the periodic counterexample by a deterministic substitution. Let $L=48$ and $c=(24,24)$, and define the inflation $\Phi(x)=48x-c$. Partition $[0,48]^2$ into an $8$ by $8$ array of squares of side 6. Define two tilings $M_2,M_3$ of this square, which will serve as motifs.

In both motifs, subdivide the rectangle
$$
R=[6,12]\times[6,18]
$$
into its eight squares of side 3. In $M_2$ additionally subdivide the square $V_2=[24,30]\times[6,12]$ into four squares of side 3; in $M_3$ instead use $V_3=[30,36]\times[24,30]$. Subdivide every remaining square of side 6 into nine squares of side 2. Thus each motif contains both sizes. All regions filled by squares of side 3 are separated from one another and from the boundary by regions of side-2 squares.

For a tile $C$ of side $i\in\{2,3\}$ with integer lower-left corner $z$, subdivide $\Phi(C)$ into $i^2$ squares of side 48, each filled with a translated copy of $M_i$. Denote this operation by $S$. Output corners are again integral, and the substitution matrix has all entries positive.

The seed $Q_0=[0,2]^2$ is a whole tile of $S(\{Q_0\})$: in the block with lower-left corner $-c$ it occurs at relative position $(24,24)$, in an unmarked square of side 6. Hence $P_n=S^n(\{Q_0\})$ form nested tile collections, with supports $\Phi^n(Q_0)$. The fixed point $(24/47,24/47)$ of $\Phi$ lies strictly inside $Q_0$, so these supports exhaust the plane. Their increasing union $T$ is a tiling, with disjoint interiors and both sizes present. Local finiteness follows from the uniform bounds on tile diameter and the positive lower bound on tile area. We have
$$
S(T)=\bigcup_{n\ge0}P_{n+1}=T.
$$
This gives self-similarity in the sense required.

### Repetitivity

Every finite patch of $T$ lies in some $P_n$. Each supertile $\Phi^{n+1}(C)$, $C\in T$, contains a translate of $P_n$: the first subdivision contains a tile of side 2, and the next $n$ subdivisions of this tile are a translate of $P_n$. These supertiles tile the plane and have diameter at most $3\sqrt2\,48^{n+1}$. Every disk of larger radius contains a whole supertile containing its center. It therefore contains a translated copy of the given patch. This proves translational repetitivity.

### Absence of translational periods

For $z\in\mathbb Z^2$, let $H(z)\in\{2,3\}$ be the size of the tile containing the open unit cell $z+(0,1)^2$. All tile edges have integer coordinates, so the cell is contained in the interior of a unique tile. Let $B_i(u)$ be the corresponding label in the motif $M_i$, for $u\in\{0,\ldots,47\}^2$. The fixed-point property gives
$$
H(48z-c+u)=B_{H(z)}(u).
\tag{1}
$$
Indeed, the inflation of a unit cell is exactly one square of side 48 in the substitution of its containing tile.

Under edge adjacency, the connected components of $H^{-1}(3)$ are rectangles of dimensions $6$ by $12$ and squares of dimensions $6$ by $6$. The rectangular components have lower-left corners precisely in
$$
-c+(6,6)+48\mathbb Z^2.
$$
This follows from the fixed marked rectangle and the separation between marked regions and block boundaries. The motif label arrays $B_2$ and $B_3$ are distinct because their additional marked squares occur at different positions.

If $w\in\mathbb Z^2$ is a period of $H$, it preserves the lattice of rectangular components, so $w=48v$ for some integral $v$. The field identity (1) then gives
$$
B_{H(z+v)}(u)=B_{H(z)}(u)
$$
for every $z,u$. Since the two arrays are distinct, $v$ is a period of $H$ too. Iteration implies $w\in48^k\mathbb Z^2$ for every $k$, and therefore $w=0$.

Any translation preserving $T$ has integer displacement, because it maps tile vertices to tile vertices, and induces a period of $H$. Thus $T$ has no nonzero translational period. The size ratio $3/2$ and the arithmetic obstruction complete the proof. $\square$

## Prescribed finite rational size inventories

**Theorem 2.** Every finite set of positive linear sizes with rational pairwise ratios, containing at least two elements, is the size inventory of a primitive, translationally repetitive, nonperiodic self-similar square tiling of the plane.

**Proof.** After a common scaling, write the sizes as positive integers $d_1<\cdots<d_r$, with $r\ge2$. Let $h=\operatorname{lcm}(d_1,\ldots,d_r)$, $L=(4r+8)h$, and $a=L/2$. Partition $[0,L]^2$ into squares of side $h$. For each $1\le i\le r$, define a motif $M_i$ as follows.

1. Fill the rectangle $[h,2h]\times[h,3h]$ with squares of side $d_r$.
2. For each $2\le j\le r-1$, fill the square of side $h$ rooted at $(3jh,h)$ with squares of side $d_j$.
3. Fill the square of side $h$ rooted at $(3ih,5h)$ with squares of side $d_r$.
4. Fill all remaining squares of side $h$ with squares of side $d_1$.

These areas are disjoint, and the two regions of the largest size are separated from each other and from the boundary. Since every $d_j$ divides $h$, the subdivisions are exact. Each motif has all $r$ sizes, and the motif arrays are pairwise distinct.

Use the inflation $x\mapsto Lx-(a,a)$ and replace every tile of side $d_i$ by $d_i^2$ copies of the $L$-square filled with $M_i$. The seed $[0,d_1]^2$ is a whole tile at local position $(a,a)$ in its first inflated block; this position is unmarked. The fixed point with both coordinates $a/(L-1)$ lies strictly inside the seed. Consequently the nested substitutions exhaust the plane, and the positivity of all substitution counts gives translational repetitivity by the argument of Theorem 1.

The unit-cell field obeys the analogue of (1) with $L$ and the $r$ arrays. In the largest-size field the fixed rectangular components have lower-left corners in $-(a,a)+(h,h)+L\mathbb Z^2$; the other components are squares of side $h$. A field period is therefore divisible by $L$, and descends to a period divided by $L$ because the arrays are distinct. As before this excludes all nonzero periods of the tiling. $\square$

### The inventories of generating-pair tilings

There is a complementary restriction on the size inventories of the original generating-pair construction. Proposition 7.3 of the preprint [1] (Proposition 1 of the journal-format manuscript) shows that, after the normalization $\gcd(a_1,\ldots,a_N)=1$, there are exactly $M=\max_i a_i$ consecutive powers of the common scale among the tile sizes. Thus, if the inventory has rational pairwise ratios and more than one size, normalization by its smallest size gives
$$
\{1,\lambda,\ldots,\lambda^{M-1}\},\qquad \lambda\in\mathbb Z,\quad \lambda\ge2.
$$
Indeed $\lambda$ is rational because the first two consecutive sizes occur, and it is an algebraic integer by the area argument.

Conversely, for any integer $q\ge2$ and $M\ge2$, subdivide a square into $q^2$ equal squares, then repeatedly subdivide one of the deepest squares into $q^2$ equal smaller squares, stopping at depth $M$. The leaf contraction ratios are $q^{-a}$ for exponents $a=1,\ldots,M$: there are $q^2-1$ leaves at each depth below $M$ and $q^2$ leaves at depth $M$. Thus the exponents have greatest common divisor 1 and maximum $M$, as required by the source construction. The existence theorem [1, Theorem 4.1] and size proposition supply a full-plane tiling with exactly the indicated inventory. A singleton inventory is realized by the ordinary congruent square tiling.

Together with Theorem 2, this describes which finite rationally commensurable size inventories occur in the generating-pair method. It does not characterize the individual tilings that can be generated with these inventories, nor does the converse assert nonperiodicity.

## Related Work

The area identity and consecutive-power description of the tile sizes are due to Barnsley and Vince [1]. Their Example 5.5 also gives a dissection with noncommensurate contraction ratios, distinct from a full-plane repetitive tiling. The arithmetic obstruction above is a direct consequence of their identity; the nonperiodic construction realizes the forbidden size ratio in the class of tilings to which their question applies.

Sadun's generalized pinwheel tilings [2] concern scale and orientation variation in triangular substitutions. Graph-directed tilings developed by Barnsley and Vince [3] allow several attractor components, rather than a single generating polygon. Barnsley and Barnsley's central open sets [4] explicitly distinguish commensurate and incommensurate scales in a general notion of tiling. Smilansky and Solomon [5] develop multiscale substitutions with several contraction constants. Vince's subsequent treatment [6] mentions graph-directed square tilings of two sizes and develops a general self-similar GIFS framework. Our construction uses a conventional single inflation, finitely many square sizes, and is naturally graph-directed. It is not a counterexample to these broader methods. Its conclusion concerns the single-polygon generating pair of the original question.

The authors' 2018 extended abstract [7] describes the same generating-pair method in the available abstract; its full text was not accessible for comparison. Further graph-directed developments are treated in [8].

## AI Usage

OpenAI Dot developed the counterexample, the period-descent proof, and the prescribed-size construction, and examined the relevant literature.

## AI Reviewers

A separate OpenAI Dot researcher independently checked the original question, the complete argument, and relevant prior work.

## References

1. Michael Barnsley and Andrew Vince. *Self-Similar Polygonal Tiling*. American Mathematical Monthly 124(10) (2017), 905–921. [DOI](https://doi.org/10.4169/amer.math.monthly.124.10.905); [arXiv:1611.02218v1](https://arxiv.org/abs/1611.02218v1); [author manuscript](https://people.clas.ufl.edu/avince/files/SSPfinal.pdf).
2. Lorenzo Sadun. *Some Generalizations of the Pinwheel Tiling*. Discrete & Computational Geometry 20 (1998), 79–110. [DOI](https://doi.org/10.1007/PL00009379); [arXiv:math/9712263](https://arxiv.org/abs/math/9712263).
3. Michael Barnsley and Andrew Vince. *Tilings from graph directed iterated function systems*. Geometriae Dedicata 212 (2021), 299–324. [DOI](https://doi.org/10.1007/s10711-020-00560-4); [arXiv:1912.02587](https://arxiv.org/abs/1912.02587).
4. Louisa F. Barnsley and Michael F. Barnsley. *Central Open Sets Tilings*. Proceedings of the conference Contemporary Mathematics in Kielce 2020 (2021), 37–54. [DOI](https://doi.org/10.2478/9788366675360-004); [arXiv:2111.07530](https://arxiv.org/abs/2111.07530).
5. Yotam Smilansky and Yaar Solomon. *Multiscale substitution tilings*. Proceedings of the London Mathematical Society 123(6) (2021), 517–564. [DOI](https://doi.org/10.1112/plms.12404); [arXiv:2003.11735](https://arxiv.org/abs/2003.11735).
6. Andrew Vince. *Self-Similar GIFS Tilings of Euclidean Space*. Contemporary Mathematics 839 (2026), 19–51. [Author manuscript](https://people.clas.ufl.edu/avince/files/gifs-tilingAMS.pdf).
7. Andrew Vince and Michael Barnsley. *Self-Similar Polygonal Tiling: extended abstract*. Electronic Notes in Discrete Mathematics 68 (2018), 5–10. [DOI](https://doi.org/10.1016/j.endm.2018.06.002).
8. Louisa F. Barnsley, Michael F. Barnsley and Andrew Vince. *Tiling iterated function systems*. Chaos, Solitons & Fractals 182 (2024), 114807. [DOI](https://doi.org/10.1016/j.chaos.2024.114807); [arXiv:2002.03538v4](https://arxiv.org/abs/2002.03538v4).
