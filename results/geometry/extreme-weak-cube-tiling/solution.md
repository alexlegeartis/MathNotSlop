# An Extreme Weak Tiling of the Cube with Fractional Weights

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

Kolountzakis, Lev and Matolcsi asked whether every extreme weak tiling of the complement of a convex body is a proper tiling. For the three-dimensional cube we give a counterexample with weights $1$ and $1/2$. A cycle of five overlapping cubes forces the fractional weights even among nonperiodic competitors. We also show that dimension three is the first in which the assertion fails.

## 1. The question

For a convex body $K\subset\mathbb R^d$ let $W(K)$ be the convex set of positive locally finite Borel measures $\nu$ such that

$$
\mathbf 1_K*\nu=\mathbf 1_{K^c}\qquad\text{almost everywhere}.
$$

A tiling is *proper* if $\nu$ is a sum of unit point masses. Every proper tiling is extreme in $W(K)$. Kolountzakis, Lev and Matolcsi [1, Question 7.3] asked whether the converse holds. Their Theorem 1.4 guarantees that a proper tiling exists whenever $W(K)$ is nonempty, but does not classify its extreme points.

It is convenient to include the original tile. The change of variables $\mu=\delta_0+\nu$ is an affine bijection from $W(K)$ onto the positive locally finite measures satisfying

$$
\mathbf 1_K*\mu=1\quad\text{almost everywhere},\qquad \mu(\{0\})=1. \tag{1}
$$

Indeed every atom in a positive tiling of level one has mass at most one. This bijection preserves both extremality and properness.

## 2. A counterexample in dimension three

**Theorem 1.** For every $d\ge3$, the set $W([0,2]^d)$ has an extreme point which is not a proper tiling.

*Proof.* Let $d=3$. Write $abc$ for the vector $(a,b,c)$ and set

$$
H=\{012,020,032,102,121,123,201,203,210,222,230,302,320,322\}.
$$

Give the points of $4\mathbb Z^3$ weight one and the points of $H+4\mathbb Z^3$ weight $1/2$. All other points have weight zero. Let $\mu$ be the resulting measure.

To check coverage, write $w(v)=2\mu(\{v\})$ for $v\in\mathbb Z^3$. The doubled weight covering the open unit cell $v+(0,1)^3$ is

$$
\sum_{e\in\{0,1\}^3} w(v-e).
$$

For each $i,j$ form the four entries $c_k(i,j)=\sum_{p,q\in\{0,1\}}w(i-p,j-q,k)$, $0\le k<4$. With rows indexed by $i$ and columns by $j$, both starting at zero, the strings $c_0c_1c_2c_3$ are

$$
\begin{pmatrix}
 2020&2020&2020&2020\\
 2020&2020&1111&1111\\
 1111&1111&1111&1111\\
 1111&1111&2020&2020
 \end{pmatrix}.
$$

Every consecutive pair, including the last and first entries, sums to two. This proves (1). In particular each open unit cell is covered by one cube of weight one or by exactly two cubes of weight $1/2$.

Suppose $\mu=(\mu_1+\mu_2)/2$, where both measures satisfy (1). By positivity both are supported on the same discrete set as $\mu$, possibly on a subset. The single-cube cells force the unit masses in each measure. If two cubes of weight $1/2$ have intersecting interiors, they share an open unit cell. The weights assigned to them by $\mu_1$ must therefore sum to one. The same holds for $\mu_2$.

Consider the following cycle in the actual integer lattice:

$$
012\longrightarrow102\longrightarrow201\longrightarrow210
 \longrightarrow121\longrightarrow012 .
$$

Consecutive vertices differ by at most one in every coordinate. The five weight equations around the cycle force each weight to be $1/2$. This argument applies separately to every translate of the cycle by $4\mathbb Z^3$. Each remaining representative in the top row below overlaps a forced cube in the bottom row:

$$
\begin{array}{c|ccccccccc}
 \text{representative}&020&032&123&203&222&230&302&320&322\\
 \text{neighbor}&121&121&012&102&121&121&201&210&412
 \end{array}
$$

Here $412=012+(4,0,0)$. Translating these pairs proves $\mu_1=\mu_2=\mu$ without assuming either competitor is periodic. Thus $\mu-\delta_0$ is the required extreme point.

For $d>3$, take the product of $\mu$ with the counting measure on $2\mathbb Z^{d-3}$. The layers have disjoint interiors in the last $d-3$ coordinates. Positivity again restricts each competitor to the displayed support, and the unit-cell and cycle equations in each layer force every weight as before. ∎

After rescaling the cube to side one, every nonzero vector of the support has a nonzero integer coordinate, in agreement with the weak Keller condition of Chen, Fan, Kolountzakis and Lai [2, Theorem 1.2]. The condition applies to each vector relative to the original cube, not to all pairwise differences.

## 3. The lower dimensions

**Theorem 2.** For every convex body $K\subset\mathbb R^d$, $d=1,2$, all extreme points of $W(K)$ are proper tilings.

*Proof.* We may translate $K$ and apply an invertible linear change of coordinates, pushing the measures forward by the linear part. Boundaries of convex bodies may be omitted in the convolution by Fubini's theorem.

For $K=[0,1]$, differentiation of (1) in distributions gives $\mu=\tau_1\mu$, where $\tau_v$ denotes translation by $v$. Each period has mass one, so the atom at zero forces $\mu$ to be counting measure on $\mathbb Z$.

In dimension two the classification recalled in [1, Section 1.4] leaves only parallelograms and centrally symmetric hexagons: the polygon is centrally symmetric and its belt consists of four or six edges.

*Parallelograms.* Normalize to the unit square. We first show that $\mu$ is a sum of two positive measures, one periodic in each coordinate direction. Taking the mixed derivative of (1) gives

$$
(I-\tau_{(1,0)})(I-\tau_{(0,1)})\mu=0 .
$$

Translate the restriction of $\mu$ to each cell $(i,j)+[0,1)^2$ back to $[0,1)^2$ and denote it by $\mu_{ij}$. Use as a common dominating finite measure, for instance,

$$
\sigma=\sum_{i,j\in\mathbb Z}
 2^{-|i|-|j|}\frac{\mu_{ij}}{1+\mu_{ij}([0,1)^2)} .
$$

The densities $f_{ij}=d\mu_{ij}/d\sigma$ satisfy, simultaneously almost everywhere,

$$
f_{ij}=f_{i0}+f_{0j}-f_{00},
$$

by telescoping the mixed difference. Thus $f_{ij}=a_i+b_j$ with $a_i=f_{i0}-\inf_k f_{k0}\ge0$ and $b_j=\inf_k f_{kj}\ge0$. Reassembling the cells gives $\mu=\alpha+\beta$, with $\alpha$ periodic in the second coordinate and $\beta$ periodic in the first.

The convolution $\mathbf 1_K*\alpha$ depends only on the first coordinate, since integration in the second spans one period. Likewise $\mathbf 1_K*\beta$ depends only on the second coordinate. Their sum is one almost everywhere, so each is constant almost everywhere. Write the constants as $c$ and $1-c$. The masses at zero are at most these constants, hence equal them by (1). A zero-level summand vanishes by positivity. Normalizing any nonzero summand by its level gives a measure satisfying (1). Consequently an extreme $\mu$ is periodic in at least one coordinate.

Suppose $\mu$ is periodic in the first coordinate. Its marginal $\rho(B)=\mu([0,1)\times B)$ satisfies $\mathbf 1_{[0,1)}*\rho=1$ almost everywhere and has a unit atom at zero. The interval argument gives $\rho=\sum_{j\in\mathbb Z}\delta_j$. Thus each row $j$ is determined by a probability on $[0,1)$, repeated with period one, and the zeroth row has phase zero. Any choice of these probabilities with the same zeroth row satisfies (1). A non-Dirac row could be split by conditioning on a Borel set of probability strictly between zero and one and on its complement. This contradicts extremality. Thus all rows are proper. The other direction is identical.

*Hexagons.* Consider a translate with weight one, initially $K$ itself. At one of its vertices the three edge directions give six rays, cyclically bounding six open sectors. The tile's interior occupies two consecutive sectors near the vertex: the two incident edge rays are separated on the interior side by one further ray, by central symmetry.

For almost every direction inside each sector the total weight of the tiles entering that sector at the vertex is one. Indeed, use polar coordinates at the vertex in (1), then take radii tending to zero through radii of equality. Dominated convergence applies since only translations in a fixed compact set contribute. Away from the six rays the limiting indicator for each translate records whether the direction enters its interior at the vertex, and is constant within each sector.

The original tile saturates its two sectors, so almost every other contributing translate occupies a consecutive block in the four remaining sectors. Such a block has length two for a vertex contact and three for an edge contact. Number the four sectors in order. All blocks covering sector one also cover sector two and already give it weight one. Similarly sector four forces the entire weight of sector three. Thus only blocks $\{1,2\}$ and $\{3,4\}$ occur with positive total weight. Each specifies a unique translated vertex of the hexagon, so both neighboring tiles have weight one.

These neighbors match the full incident edges, since opposite edges have equal lengths. Repeat at every vertex of every unit-weight tile. The union of the closed unit-weight tiles is open, by the edge and vertex coverage just proved. It is also closed by local finiteness, so it is the whole plane. These tiles alone give level one almost everywhere, leaving no further positive measure. ∎

## AI Usage

OpenAI Dot found the example by a finite linear program, developed the proofs and drafted the note. The coverage and overlap checks above use only integers.

## References

1. M. N. Kolountzakis, N. Lev and M. Matolcsi. [Spectral sets and weak tiling](https://arxiv.org/pdf/2209.04540v3#page=17). Sampling Theory, Signal Processing, and Data Analysis 21 (2023), Paper 31.

2. T. Chen, S. Fan, M. N. Kolountzakis and C.-K. Lai. [Weak tiling by unions of non-overlapping unit cubes](https://arxiv.org/abs/2609.34852). Preprint, 2026.
