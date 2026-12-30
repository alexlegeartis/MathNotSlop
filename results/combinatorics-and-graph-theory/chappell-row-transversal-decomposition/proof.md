# A counterexample to Chappell’s row-transversal conjectures (1998)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## The original questions

A row-Latin rectangle based on $k$ is an $m\times n$ array on $[k]=\{1,\ldots,k\}$ with distinct symbols in each row. A transversal contains one cell in every column, in distinct rows, with distinct symbols.

Chappell’s [1998 preprint, p. 8, Conjecture 4.4](https://arxiv.org/pdf/math/9807036v1#page=8) asks whether $m\ge n^2$ forces $n$ rows whose cells are the union of $n$ transversals. [Conjecture 4.7, p. 9](https://arxiv.org/pdf/math/9807036v1#page=9) asks for the corresponding assertion over a matroid, with independent $n$-sets as rows and independent transversals. Because the selected subarray and the $n$ transversals both contain $n^2$ cells in total, the required transversals must be cell-disjoint. The source explicitly relates the two conjectures via the free matroid.

## Theorem

There is a $9\times3$ row-Latin rectangle based on $4$ in which no three rows admit a decomposition into three transversals. The same rectangle refutes the matroid assertion for both the free matroid on four elements and the rank-three uniform matroid on four elements.

## Proof

Use five row types, with the indicated multiplicities.

| Type | Column 1 | Column 2 | Column 3 | Multiplicity |
|---|---:|---:|---:|---:|
| A | 1 | 2 | 3 | 2 |
| B | 2 | 1 | 4 | 2 |
| C | 1 | 4 | 2 | 2 |
| D | 3 | 2 | 4 | 2 |
| E | 4 | 1 | 3 | 1 |

Every row contains three different symbols, and the total number of rows is nine.

### The two possible partitions

Order any three distinct chosen row positions as $X,Y,Z$; their types may repeat. Each transversal uses all three chosen rows and columns. Index the transversals by the column $t$ of the cell in row $X$. Since the cells of $Y$ must be used exactly once and its assigned columns must differ from those of $X$, its assignment is a fixed-point-free permutation of the three columns. The only two such permutations are the two cycles $t\mapsto t+1$ and $t\mapsto t-1$ modulo three (representatives $1,2,3$). The column in $Z$ is then the remaining one.

Thus there are precisely two possible cell partitions, represented by the value triples

$$
\begin{aligned}
\mathcal D_+(X,Y,Z)&=\{(X_t,Y_{t+1},Z_{t-1}):t=1,2,3\},\\
\mathcal D_-(X,Y,Z)&=\{(X_t,Y_{t-1},Z_{t+1}):t=1,2,3\}.
\end{aligned}
$$

A partition is a decomposition into transversals exactly when every displayed value triple consists of different symbols. Relabeling the chosen row positions does not add other possibilities.

### A repeated row type

No type occurs three times. If two rows have the same type $X$ and the other has type $Y$, then the diagonal containing $Y_j$ also uses one $X$-cell from each of the other two columns. Hence if $Y_j$ repeats a symbol of $X$ outside column $j$, both possible decompositions fail.

The table gives a witnessing column for all possible cases. An entry such as $232_1$ denotes the two complementary symbols of $X$ in column order followed by $Y_1$, with the subscript specifying $j$.

| Repeated $X$ / other $Y$ | A | B | C | D | E |
|---|---|---|---|---|---|
| A | — | $232_1$ | $122_3$ | $233_1$ | $131_2$ |
| B | $141_1$ | — | $141_1$ | $242_2$ | $144_1$ |
| C | $122_2$ | $422_1$ | — | $122_2$ | $424_1$ |
| D | $323_3$ | $242_1$ | $344_2$ | — | $244_1$ |

Every displayed triple repeats a symbol. Type E cannot repeat.

### Three distinct row types

Order the types alphabetically as $X,Y,Z$. For each of the ten distinct choices, the table lists a forbidden diagonal in each partition. The subscript is the column $t$ in $X$: for example, $112_1$ for $ABC$ in $\mathcal D_+$ represents $(A_1,B_2,C_3)=(1,1,2)$.

| Types | Bad diagonal in $\mathcal D_+$ | Bad diagonal in $\mathcal D_-$ |
|---|---|---|
| ABC | $112_1$ | $144_1$ |
| ABD | $114_1$ | $224_2$ |
| ABE | $113_1$ | $141_1$ |
| ACD | $144_1$ | $122_1$ |
| ACE | $224_2$ | $121_1$ |
| ADE | $244_2$ | $141_1$ |
| BCD | $244_1$ | $222_1$ |
| BCE | $411_3$ | $221_1$ |
| BDE | $223_1$ | $133_2$ |
| CDE | $444_2$ | $141_1$ |

Every value triple repeats a symbol. All possible choices of three rows and both possible partitions have therefore been exhausted, proving Conjecture 4.4 false.

An independent transversal in the free matroid on $[4]$ has exactly the same distinct-symbol condition. Also, each row is a basis of the uniform matroid $U_{3,4}$, and every three-element set of distinct symbols is independent in that matroid. The array thus refutes Conjecture 4.7 as well. $\square$

## Related work and scope

Drisko’s [1998 single-transversal theorem](https://doi.org/10.1006/jcta.1998.2894) guarantees one transversal for $m\ge 2n-1$; Chappell’s Theorem 2.1 gives its matroid counterpart. Chappell’s own Example 4.2 and Proposition 4.3 construct arrays with $n^2-1$ rows having no decomposable $n$-row subarray, and Figure 5 gives a second $8\times3$ example. The present witness crosses the proposed threshold $m=n^2=9$.

[Kotlar–Ziv (2012)](https://doi.org/10.37236/2229) give a lower bound for a single partial independent transversal; their [2014 preprint](https://arxiv.org/abs/1407.7321v1), [published in 2015](https://doi.org/10.1016/j.disc.2014.12.005), supplies a single full-size rainbow set in an intersection of two matroids. [Aharoni–Kotlar–Ziv (2013)](https://doi.org/10.1007/978-88-7642-475-5_86) and their [2015 preprint](https://arxiv.org/abs/1405.3119v3), [published in 2016](https://doi.org/10.1016/j.jctb.2016.01.002), concern partial independent transversals, including the latter paper’s bound $n-\sqrt n$ in row-matroidal Latin squares. [Bérczi–Király–Yamaguchi–Yokoi (2024)](https://arxiv.org/abs/2412.15457v1) discuss the rainbow arborescence problem and these single-set results. [Berger–McGinnis (2025)](https://arxiv.org/abs/2511.03135v1), Theorem 1.7, treat one common independent rainbow set under varying input-set sizes. [Wanless’s 2011 survey](https://doi.org/10.1017/CBO9781139004114.010), Section 10, discusses genuine Latin rectangles and the single-transversal theorem. These are different from decomposing a selected set of whole rows.

The result concerns only the linked Conjectures 4.4 and 4.7. The disjoint packing assertions 4.1 and 4.6, the uniqueness question 4.5, and the exact largest possible number of rows in a counterexample are not addressed.

## AI Usage

OpenAI Dot developed the explicit counterexample and the finite partition proof.

## AI Reviewers

Two separate OpenAI Dot agents independently reviewed the exact statement, proof, and relevant literature, including independent verification of the finite cases.

## Reference to the original question

Glenn G. Chappell, *A Matroid Generalization of a Result on Row-Latin Rectangles*, [arXiv:math/9807036v1](https://arxiv.org/abs/math/9807036v1), 8 July 1998, pp. 8–9, Conjectures 4.4 and 4.7. Journal of Combinatorial Theory, Series A 88(2), 235–245, 1999. [DOI:10.1006/jcta.1999.2999](https://doi.org/10.1006/jcta.1999.2999).
