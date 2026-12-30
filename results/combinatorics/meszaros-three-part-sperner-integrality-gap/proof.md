# A Strict Three-Part Sperner Integrality Gap (Griggs 1991, Mészáros 2015)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For three parts of size 18, the largest three-part Sperner family has at most 2,041,440,823,060,219 members, while a partition of the power set into monochromatic chains requires at least 2,041,440,823,060,220 chains. This disproves the proposed equality of Griggs (1991), reiterated in the three-part case by Mészáros (2015). The bound is certified by an explicit rational solution of the established binomial-weighted line-packing relaxation and a matching dual. A sparse integer linear combination of the equality constraints proves that its optimum is unattainable by an integral solution.

## Original question

For a finite ground set partitioned into parts $X_1,\ldots,X_k$, a $k$-part Sperner family contains no distinct $A\subset B$ for which $B\setminus A$ is contained in a single part. A monochromatic chain is an increasing inclusion chain whose entire increase occurs in a single part; singleton chains are allowed. Every $k$-part Sperner family meets each monochromatic chain at most once.

Jerrold R. Griggs, [*Monochromatic chain partition of $B_n$*, Problem Session, Oberwolfach report 43/1991, pp. 17–18](https://oda.mfo.de/bitstream/handle/mfo/579/full-text.pdf?isAllowed=y&sequence=1#page=18), asks, with $S$ the maximum size of a $k$-color Sperner family for the given coloring:

> Prove that $B_n=(2^{[n]},\subseteq)$ can be partitioned into $S$ monochromatic chains.

The three-part specialization was posed explicitly again by András Mészáros, [*New bounds for 3-part Sperner families*](http://mjcnt.phystech.edu/en/article.php?id=103), Moscow Journal of Combinatorics and Number Theory **5** (2015), 255–273, in [Section 4, p. 12, inequality (2) of its published Hungarian version](https://real-j.mtak.hu/6518/13/matlap_2015_2.pdf#page=14), *Új korlátok 3 részes Sperner-családokra*, Matematikai Lapok **21** (2015), no. 2, 1–17:

> Természetes kérdés, hogy az egyenlőtlenség helyettesíthető-e egyenlőséggel.
>
> (A natural question is whether the inequality can be replaced by equality.)

The inequality is

$$
\max\{|\mathcal F|:\mathcal F\text{ is a 3-part Sperner family}\}
\le \min\{|\mathcal C|:\mathcal C\text{ is a monochromatic chain partition}\}.
$$

Mészáros reported no integral/fractional gap for the tested part sizes at most 15 and anticipated one for larger parts. His [Lemma 4.5 and Remark 4.6, p. 13](https://real-j.mtak.hu/6518/13/matlap_2015_2.pdf#page=15), show why the strict gap settles the question.

## Theorem

Let $X=X_1\sqcup X_2\sqcup X_3$ with $|X_1|=|X_2|=|X_3|=18$. If $M$ is the largest cardinality of a 3-part Sperner family and $C$ is the minimum number of monochromatic chains partitioning $2^X$, then

$$
M\le2041440823060219<2041440823060220\le C.
$$

The optimum of the usual binomial-weighted fractional line-packing relaxation is exactly $2041440823060220$.

## Proof

### Integer and fractional line packing

Write $W_{ijk}=\binom{18}{i}\binom{18}{j}\binom{18}{k}$ for $0\le i,j,k\le18$.

Consider the maximum of $\sum_{i,j,k}W_{ijk}x_{ijk}$ over $x_{ijk}\in\{0,1\}$ with every coordinate-line sum at most one. A union of complete rank types $(i,j,k)$ for which $x_{ijk}=1$ is a 3-part Sperner family of precisely the indicated cardinality.

Conversely, fix any 3-part Sperner family and choose independent uniformly random maximal chains in each of the three Boolean lattices $2^{X_t}$. Their Cartesian product meets the family in rank types forming a feasible integral line packing: two members on the same line agree in two parts and are comparable in the third. A particular member of rank type $(i,j,k)$ lies in the product with probability $1/W_{ijk}$. The expected weight of the selected types is therefore the cardinality of the family. Some such product attains at least that cardinality. Thus $M$ equals the integral optimum. This is the classical homogeneous-family reduction, recalled here for completeness.

Let $L$ be the optimum when $x_{ijk}\ge0$ replaces integrality. The line constraints already imply $x_{ijk}\le1$. For any such fractional packing, give each subset of type $(i,j,k)$ weight $x_{ijk}$. Every monochromatic chain has total weight at most one since its two fixed ranks agree and its varying rank takes distinct values. Summing along a chain partition yields $L\le C$.

### An exact certificate of the fractional optimum

Set $V=2041440823060220$.

For a rank $i$, write $a=|i-9|\in\{0,\ldots,9\}$. The multiplicity of each weight class is $m_0=1$, $m_a=2$ for $a>0$, and its weight is $w_a=\binom{18}{9+a}$. Explicitly,

$$
(w_a)_{a=0}^9=(48620,43758,31824,18564,8568,3060,816,153,18,1).
$$

Use the symmetric matrix $S$ specified by its upper-triangular entries below.

| $(a,b)$ | $S_{ab}$ | $(a,b)$ | $S_{ab}$ | $(a,b)$ | $S_{ab}$ |
| --- | --- | --- | --- | --- | --- |
| (0,0) | 229866063856000 | (2,2) | 67859881545456 | (4,8) | 0 |
| (0,1) | 195501087309528 | (2,3) | 23203234598076 | (4,9) | 5524524 |
| (0,2) | 113792250346632 | (2,4) | 4532294508066 | (5,5) | 1636246849968 |
| (0,3) | 37911692734812 | (2,5) | 241025185224 | (5,6) | 225121762404 |
| (0,4) | 7310332653858 | (2,6) | 10632582612 | (5,7) | 468180 |
| (0,5) | 547651271016 | (2,7) | 282690756 | (5,8) | 0 |
| (0,6) | 29088465876 | (2,8) | 1432080 | (5,9) | 0 |
| (0,7) | 820042974 | (2,9) | 0 | (6,6) | 136066580568 |
| (0,8) | 7446816 | (3,3) | 24709772375496 | (6,7) | 12923703144 |
| (0,9) | 14586 | (3,4) | 2635326970146 | (6,8) | 718656300 |
| (1,1) | 167572360551024 | (3,5) | 52082278344 | (6,9) | 0 |
| (1,2) | 99020031234696 | (3,6) | 917351892 | (7,7) | 5188787532 |
| (1,3) | 32885034842556 | (3,7) | 65014596 | (7,8) | 241736940 |
| (1,4) | 6239565292194 | (3,8) | 0 | (7,9) | 2340900 |
| (1,5) | 411073801416 | (3,9) | 0 | (8,8) | 79623648 |
| (1,6) | 19376290260 | (4,4) | 6794681925564 | (8,9) | 2004912 |
| (1,7) | 478599300 | (4,5) | 232865374230 | (9,9) | 262548 |
| (1,8) | 2720952 | (4,6) | 36424404 |  |  |
| (1,9) | 0 | (4,7) | 0 |  |  |

All entries are nonnegative, and for all $a,b,c\in\{0,\ldots,9\}$,

$$
S_{ab}+S_{ac}+S_{bc}\ge6w_aw_bw_c. \tag{1}
$$

Let $B$ be the set of ordered triples attaining equality. It consists of the coordinate permutations of precisely the 44 nondecreasing triples in the following table. Define $Z_{abc}$ by these values and coordinate symmetry, and set $Z_{abc}=0$ outside $B$.

| $(a,b,c)$ | $Z_{abc}$ | $(a,b,c)$ | $Z_{abc}$ | $(a,b,c)$ | $Z_{abc}$ |
| --- | --- | --- | --- | --- | --- |
| (0,0,0) | 1 | (1,3,4) | 1/2 | (2,6,7) | 3/2 |
| (0,1,1) | 2 | (1,4,4) | 2 | (2,7,8) | 5/2 |
| (0,2,2) | 2 | (1,4,5) | 3/2 | (2,8,9) | 3/2 |
| (0,3,3) | 2 | (1,5,5) | 2 | (3,4,5) | 1 |
| (0,4,4) | 2 | (1,5,6) | 1/2 | (3,5,6) | 1 |
| (0,5,5) | 2 | (1,6,6) | 2 | (3,5,7) | 2 |
| (0,6,6) | 2 | (1,6,7) | 3/2 | (3,6,7) | 1 |
| (0,7,7) | 2 | (1,7,7) | 2 | (3,6,8) | 2 |
| (0,8,8) | 2 | (1,7,8) | 1/2 | (3,7,8) | 1 |
| (0,9,9) | 2 | (1,8,8) | 2 | (3,8,9) | 1 |
| (1,1,1) | 3/2 | (1,8,9) | 3/2 | (4,6,8) | 2 |
| (1,1,2) | 1/2 | (1,9,9) | 2 | (4,6,9) | 2 |
| (1,2,2) | 2 | (2,3,4) | 5/2 | (4,7,9) | 2 |
| (1,2,3) | 3/2 | (2,4,5) | 3/2 | (5,7,9) | 2 |
| (1,3,3) | 2 | (2,5,6) | 5/2 |  |  |

The required finite identities for this certificate are

$$
\sum_c Z_{abc}\le m_am_b,\qquad
\sum_c Z_{abc}=m_am_b \ \text{if } S_{ab}>0, \tag{2}
$$

and

$$
\sum_{a,b,c}w_aw_bw_cZ_{abc}
=\frac12\sum_{a,b}m_am_b S_{ab}=V. \tag{3}
$$

All sums without displayed limits here and below range over $0,\ldots,9$ in each class index. These are finite arithmetic checks using the displayed tables: by symmetry, (1) and the equality condition require checking the 220 nondecreasing triples. Likewise (2) requires the 55 unordered pairs. The listed triples give 200 ordered tight triples in total. The minimum positive slack in (1) is 71604. The value in (3) follows also by multiplying (1) at equality by $Z_{abc}$ and using (2).

To attain $V$, for each rank triple $(i,j,k)$ take $a=|i-9|$, $b=|j-9|$, $c=|k-9|$, and put

$$
x_{ijk}=\frac{Z_{abc}}{m_am_bm_c}.
$$

For example, summing over $i$ with $j,k$ fixed gives $(m_bm_c)^{-1}\sum_a Z_{abc}\le1$ by (2). The other lines are analogous. Each class contains $m_am_bm_c$ rank triples, so its contribution to the objective is $w_aw_bw_c Z_{abc}$. Consequently $L\ge V$.

For any feasible original packing, (1) gives

$$
\begin{aligned}
\sum_{i,j,k}W_{ijk}x_{ijk}
&\le \frac16\sum_{i,j,k}(S_{ab}+S_{ac}+S_{bc})x_{ijk}\\
&\le\frac12\sum_{a,b}m_am_bS_{ab}=V.
\end{aligned}
$$

The second inequality follows by collecting each of the three sums along coordinate lines, using nonnegativity of $S$ and line sums at most one. Each class pair $(a,b)$ corresponds to $m_am_b$ original rank pairs. Thus $L=V$.

### A divisibility obstruction to integral optimality

Suppose an integral packing attains $V$. Equality in the preceding two inequalities forces $x_{ijk}=0$ whenever $(a,b,c)\notin B$. It also forces every original line with positive corresponding entry of $S$ to have sum one. These conditions apply to every optimum, without imposing symmetry on the packing.

Aggregate the entries of this packing into

$$
T_{abc}=\sum_{\substack{|i-9|=a,\,|j-9|=b\\|k-9|=c}}x_{ijk}.
$$

Then $T$ is nonnegative integral and supported on $B$. The tight line constraints imply

$$
\begin{array}{ll}
(E_0): &\displaystyle\sum_a T_{abc}=m_bm_c\quad\text{if }S_{bc}>0,\\[4pt]
(E_1): &\displaystyle\sum_b T_{abc}=m_am_c\quad\text{if }S_{ac}>0,\\[4pt]
(E_2): &\displaystyle\sum_c T_{abc}=m_am_b\quad\text{if }S_{ab}>0.
\end{array}
$$

Here each equation sums the $m_bm_c$, $m_am_c$, or $m_am_b$ original tight lines of the indicated classes.

Multiply these equations respectively by the coefficients $C_0(b,c)$, $C_1(a,c)$, $C_2(a,b)$ in the following table, taking unlisted coefficients to be zero.

| $(b,c)$ | $C_0$ | $(a,c)$ | $C_1$ | $(a,b)$ | $C_2$ |
|---|---:|---|---:|---|---:|
| (0,1) | -3 | (0,1) | 1 | (1,1) | -2 |
| (0,2) | 1 | (0,2) | 1 | (1,3) | -1 |
| (0,3) | -1 | (0,3) | -1 | (2,2) | 2 |
| (1,0) | 2 | (0,4) | 1 | (2,3) | -1 |
| (1,1) | -1 | (1,1) | 3 | (3,1) | -1 |
| (1,2) | 1 | (1,2) | 1 | (3,2) | 3 |
| (2,0) | -2 | (1,4) | 1 |  |  |
| (2,1) | -3 | (2,1) | 1 |  |  |
| (2,2) | -1 | (2,2) | -1 |  |  |
| (3,3) | 1 | (2,4) | 1 |  |  |
| (4,4) | -1 | (3,3) | 1 |  |  |
| (5,4) | -1 | (3,4) | 1 |  |  |

Every listed pair has its corresponding entry of $S$ strictly positive, so each used equation is valid. For every $(a,b,c)\in B$, the coefficient

$$
C_0(b,c)+C_1(a,c)+C_2(a,b)
$$

is zero except at $(3,2,4)$, where it is four. This identity can be checked on the permutations of the 44 triples in the preceding table. The combined right-hand side is

$$
\sum_{d=0}^2\sum_{u,v}C_d(u,v)m_um_v=10.
$$

Hence the indicated sum of the equations is precisely

$$
4T_{3,2,4}=10,
$$

contradicting integrality. This certifies $M<L=V$; since $M$ is an integer and $L\le C$, the claimed separated bounds follow. $\square$

## Related Work

The homogeneous-family reduction is established in Füredi, Griggs, Odlyzko and Shearer (1987), [Theorem 2, p. 145](https://www.renyi.hu/~furedi/PUBS3/furedi_058_griggs_odlyzko_shearer_Ramsey-Sperner.pdf), following earlier work of Griggs, Odlyzko and Shearer (1986). The binomial-weighted integer program and the corresponding linear relaxation are already in Aydinian, Czabarka, Erdős and Székely (2011), Section 7.2, equations (36)–(38). Their question about an XOR-type construction (Conjecture 7.1) is different; Mészáros's earlier example with parts of size 15 refutes that construction but does not produce a strict integrality gap. His own inequality (2) and Lemma 4.5 relate the chain-partition question to the gap. The present contribution is the exact fractional optimum and the explicit divisibility certificate for the actual binomial weights of three 18-element Boolean parts. The exact integer optimum, the minimum number of chains, and the smallest part sizes at which the gap occurs are not determined here.

The 1991 problem of Griggs allows arbitrary numbers of parts. Its specialization to three parts is precisely the equality tested here; this is one linked question. The cited 1991 problem-session report is the earliest exact posing established here; we do not assert that it was the first formulation. The Hungarian article identifies itself as the published Hungarian version of the Moscow Journal article; the precise section and page locators above refer to that version.

## References

1. J. R. Griggs, [*Monochromatic chain partition of $B_n$*, Problem Session](https://oda.mfo.de/bitstream/handle/mfo/579/full-text.pdf?isAllowed=y&sequence=1#page=18), *Kombinatorik geordneter Mengen*, Oberwolfach report 43/1991, 29 September–5 October 1991, pp. 17–18.
2. A. Mészáros, [*New bounds for 3-part Sperner families*](http://mjcnt.phystech.edu/en/article.php?id=103), Moscow Journal of Combinatorics and Number Theory **5** (2015), 255–273.
3. A. Mészáros, [*Új korlátok 3 részes Sperner-családokra*](https://real-j.mtak.hu/6518/13/matlap_2015_2.pdf), Matematikai Lapok **21** (2015), no. 2, 1–17. Hungarian version of the preceding article.
4. Z. Füredi, J. R. Griggs, A. M. Odlyzko and J. B. Shearer, *Ramsey-Sperner theory*, Discrete Mathematics **63** (1987), 143–152. [DOI](https://doi.org/10.1016/0012-365X(87)90004-5); [Authors' copy](https://www.renyi.hu/~furedi/PUBS3/furedi_058_griggs_odlyzko_shearer_Ramsey-Sperner.pdf).
5. J. R. Griggs, A. M. Odlyzko and J. B. Shearer, *$k$-Color Sperner theorems*, Journal of Combinatorial Theory, Series A **42** (1986), 31–54. [DOI](https://doi.org/10.1016/0097-3165(86)90005-1).
6. H. Aydinian, É. Czabarka, P. L. Erdős and L. A. Székely, *A tour of $M$-part $L$-Sperner families*, Journal of Combinatorial Theory, Series A **118** (2011), 702–725. [DOI](https://doi.org/10.1016/j.jcta.2010.09.006); [Authors' copy](https://www.renyi.hu/~elp/ConvexHull/ACES-JCTA11.pdf).

## AI Usage

OpenAI Dot developed the finite rational certificate and proof, checked the original question and related literature, and prepared this note.

## AI Reviewers

An independent OpenAI Dot researcher verified every displayed finite identity by exact arithmetic from the tables, the mathematical reduction and integer contradiction, and the original question and related literature. The review found no mathematical or statement defect and identified the earlier 1991 formulation, incorporated here.
