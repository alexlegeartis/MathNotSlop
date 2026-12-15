# Low Patch Complexity and Infinite-Rank Tiling Cohomology

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

Julien asked whether an aperiodic repetitive tiling of dimension $d$ with patch complexity $O(n^d)$ must have finite-rank rational cohomology. We construct a counterexample in every dimension $d\ge2$. In the plane, long horizontal words distinguish arbitrarily many cohomology classes. Sparse columns of increasing vertical period mark the boundaries of these words. All sufficiently high-period columns have the same horizontal surroundings at the scale being counted, keeping the patch complexity quadratic.

## 1. The question

Let $\Omega_T$ be the closure of the translation orbit of a tiling $T$ in the local tiling topology. Write $p_T(n)$ for the number of translation classes of radius-$n$ patches pointed at tile centers. For finite local complexity, different local pointing rules give equivalent growth [2, Definition 2.8 and Proposition 2.9]. We use rational Čech cohomology of the translation hull. Julien's question [1, Problem 2.5.1, p. 587] asks whether $p_T(n)=O(n^d)$ forces finite rank for aperiodic repetitive tilings, as it does in dimension one.

**Theorem 1.** For every $d\ge2$ there is an aperiodic repetitive tiling $T$ by finitely many types of labeled unit cubes, with finite local complexity, such that

$$
p_T(n)\asymp n^d,\qquad
 \dim_{\mathbb Q}\check H^r(\Omega_T;\mathbb Q)=\infty
 \quad(1\le r\le d).
$$

On the unit grid we count label arrays on translates of $\{0,\ldots,n-1\}^d$. This suffices for both bounds: a centered ball of radius $n$ contains and is contained in centered boxes of side lengths comparable to $n$. A smaller patch extends to a larger one at the same center.

## 2. The horizontal words

At level $k\ge2$ we use $k$ binary words $W_{k,i}$ of a common length $L_k$. Start with $W_{2,1}=0$, $W_{2,2}=1$, $L_2=1$. Set

$$
B_k=(k+2)2^{k+4},\qquad L_{k+1}=B_k L_k,\qquad M_k=B_k-k-2.
$$

Form $W_{k+1,i}$ by concatenating the following list of level-$k$ types:

$$
1,\quad 1,2,\ldots,k,\quad U_{k,i},\quad 1.
$$

For $1\le i\le k$, the list $U_{k,i}$ consists of $M_k$ copies of $i$. For $i=k+1$, it alternates $1,2$, starting with $1$, for $M_k$ terms. All the new words are distinct because the old words are distinct and have equal lengths.

Place $W_{k,1}$ at the integer positions in $[a_k,a_k+L_k)$, where

$$
a_2=0,\qquad a_{k+1}=a_k-L_{k+1}/2 .
$$

These placements are nested: block number $B_k/2$, numbered from zero in $W_{k+1,1}$, is a copy of $W_{k,1}$. The intervals exhaust $\mathbb Z$, since the left endpoint decreases by $L_{k+1}/2$ and the right endpoint increases by $L_{k+1}/2-L_k$. We obtain a two-sided word $w$ with a specified decomposition into level-$k$ blocks beginning at

$$
H_k=a_k+L_k\mathbb Z .
$$

Indeed, the larger words have compatible decompositions and $H_{k+1}\subset H_k$. Every type at level $k$ occurs in every level-$(k+1)$ block.

**Lemma 2.** For $m>k$ and $1\le i\le k$, at least $31/32$ of the positions in every designated block $W_{m,i}$ lie in designated blocks $W_{k,i}$.

*Proof.* At step $\ell+1$ a fraction at least $M_\ell/B_\ell=1-2^{-\ell-4}$ retains type $i$. The product of these fractions from $\ell=k$ to $m-1$ is at least $1-\sum_{\ell=2}^\infty 2^{-\ell-4}=31/32$. ∎

## 3. Marking the blocks in the plane

Let $\nu_2(y)$ denote the exponent of $2$ in a nonzero integer $y$, with $\nu_2(0)=+\infty$. Define

$$
j(x)=\max\{k\ge2:x\in H_k\}-1,\qquad
 V_j(y)=\min\{j,\nu_2(y)\}\bmod 2 .
$$

The maximum is finite: every $x$ eventually lies strictly between $a_k$ and $a_k+L_k$, two consecutive members of $H_k$. Since $H_2=\mathbb Z$ and all inclusions are proper, the values of $j$ are exactly the positive integers. Color the unit square with lower left corner $(x,y)\in\mathbb Z^2$ by

$$
T(x,y)=\big(w(x),V_{j(x)}(y)\big).
$$

**Lemma 3.** The tiling is aperiodic and repetitive. For fixed $k$, the level-$k$ block containing any given column and its type can be read from a finite neighborhood.

*Proof.* The least period of $V_j$ is $2^j$: this is a period, and $V_j(0)\ne V_j(2^{j-1})$. Any translation period of the tiling must be an integer vector $(h,v)$, since it preserves the grid. It preserves the least vertical period of each column and hence each set $H_k=\{x:j(x)\ge k-1\}$. Thus $L_k$ divides $h$ for every $k$, so $h=0$. Now every $2^j$ divides $v$, giving $v=0$.

To detect $j\ge s$ for $s\ge1$, compare values at distance $2^{s-1}$. They always agree for $j<s$. For $j\ge s$ they differ at $y$ and $y+2^{s-1}$ whenever $y\equiv2^s\pmod{2^{s+1}}$. Thus an interval of $2^{s+1}+2^{s-1}$ entries suffices. We can locate the block start at or immediately to the left of the column by testing at most $L_k$ columns, then read the word from the first labels.

Given a finite patch, choose $k$ large enough that all its columns lie strictly inside the placed $W_{k,1}$, omitting its first column. At these offsets $j\le k-2$ and $j$ is determined by the offset from $H_k$, since each $L_\ell$ with $\ell\le k$ divides $L_k$. In every designated copy of $W_{k,1}$, the same offsets therefore give both labels whenever the vertical shift is a multiple of $2^k$. There is such a copy in every level-$(k+1)$ block. These joint return vectors have bounded gaps in the plane. Thus every tiling in the hull contains every patch of $T$, so the hull is minimal. A period of any element would then be a period of $T$, as the set of tilings fixed by that translation is closed and translation-invariant. ∎

## 4. Counting square patches

**Lemma 4.** The number of different $n\times n$ arrays in $T$ is of order $n^2$.

*Proof.* Take $L_k\le n<L_{k+1}$ and call a column high if $x\in H_{k+2}$, equivalently $j(x)\ge k+1$. A window meets at most one high column.

If it meets none, the horizontal offset modulo $L_{k+1}$ and the types of at most two consecutive level-$(k+1)$ blocks determine the first labels. The offset also determines every $j(x)\le k$ in the window: membership in all $H_\ell$ up to $\ell=k+1$ is known, and membership in $H_{k+2}$ is excluded. The vertical starting phase modulo $2^k$ now suffices. The number of arrays is at most

$$
L_{k+1}(k+1)^2 2^k
 =L_k^2\frac{B_k(k+1)^2 2^k}{L_k}=o(L_k^2)
$$

as $k\to\infty$, since $L_k=\prod_{\ell=2}^{k-1} B_\ell$.

If the window meets a high column, its position in the window determines all first labels: immediately to the left of this boundary and starting at it are copies of $W_{k+1,1}$. It also determines the levels of all the other columns. We must count the pairs consisting of the starting phase $y\bmod 2^k$ and the length-$n$ word in the high column $V_j$, allowing all $j\ge k+1$.

Put $b=\lceil\log_2 n\rceil$, so $b\ge k$ for large $k$. For $k+1\le j<b$, the phase modulo $2^j$ determines the pair, giving fewer than $2^b$ possibilities in total. For $j\ge b$, the phase modulo $2^b$ gives the first component and all entries of the word except possibly one: at most one integer in the interval is divisible by $2^b$. There are at most $2^{b+1}$ pairs in this case. Thus there are $O(n)$ pairs for each of $n$ positions, proving the upper bound.

For the lower bound, take $k$ large enough that $n\ge 5\cdot2^k$. Choose a column with $j\ge\max\{k+1,b\}$. Wherever it lies inside the window, it is identifiable by the distance-$2^k$ comparison in Lemma 3; no other column passes this test. It gives at least $n$ distinct vertical words because its least period is at least $n$. Indeed, if a nonconstant periodic word had fewer than $n$ words of length $n$, the numbers at lengths $r$ and $r+1$ would coincide for some $r<n$. Each $r$-word would force its successor, giving a period smaller than $n$. All $n$ horizontal positions are possible independently of the vertical starting point. ∎

## 5. Higher dimensions and the cohomology classes

For $d>2$, append to the planar labels the $d-2$ independent coordinate labels $D(x_i)$, $3\le i\le d$, where

$$
D(u)=\nu_2(3u+1)\bmod 2 .
$$

Every finite word repeats with a power-of-two period, since its arguments are all nonzero. There is no global period: for $h\ne0$ and $s=\nu_2(h)$ choose $u$ with $3u+1\equiv2^{s+1}\pmod{2^{s+2}}$. Adding $3h$ changes the valuation to $s$. As before, a starting phase modulo $2^b$ leaves at most one undetermined bit of an $n$-word. There are at least $n$ words by the same forced-successor argument, since a two-sided orbit of a map on a finite set is periodic. Hence each new coordinate contributes a factor of order $n$ to the box complexity. The product tiling is repetitive and aperiodic by independence of the coordinates. Finite local complexity follows from the finite labeling of the grid.

*Proof of Theorem 1.* It remains to show infinite rank. By Sadun's cellular pattern-equivariant cohomology theorem [3, Theorem 4 and the coefficient convention preceding it], one computes $\check H^r(\Omega_T;\mathbb Q)$ using rational cellular cochains whose values are determined by some finite patch around each oriented cell, up to translation. The tiling has finitely many polyhedral tile types and meets face to face. Each such cochain is bounded because there are only finitely many patches at its determining radius.

Fix $1\le r\le d$ and $k\ge2$. For each $1\le i\le k$ define a cochain $F_i$ on the $r$-faces parallel to the first $r$ coordinate directions, with standard orientation: if the first coordinate ranges over $[x,x+1]$, its value is one when $x$ lies in a designated block of type $W_{k,i}$ and zero otherwise. Give opposite orientations opposite values and set $F_i=0$ on all other directions. Lemma 3 makes these cochains pattern-equivariant. They are closed: whenever an $(r+1)$-cell has faces in these directions, the two opposite ones have the same first coordinate interval and cancel.

For any rational coefficients $c_i$, not all zero, choose $i$ maximizing $|c_i|$. For every $m>k$, take an oriented $r$-dimensional grid box $Q_m$ of side $L_m$ in the first $r$ directions whose horizontal projection is a designated $W_{m,i}$ block. Test cochains $F$ by the linear functional

$$
A_m(F)=L_m^{-r}\langle F,Q_m\rangle,
$$

where $Q_m$ denotes the sum of its oriented unit $r$-cells. By Lemma 2,

$$
\left| A_m\left(\sum_{\ell=1}^k c_\ell F_\ell\right)\right|
 \ge \left(\frac{31}{32}-\frac1{32}\right)|c_i| .
$$

In contrast, every pattern-equivariant $(r-1)$-cochain $G$ satisfies

$$
|A_m(\delta G)|=L_m^{-r}|\langle G,\partial Q_m\rangle|
 \le \frac{2r}{L_m}\|G\|_\infty \longrightarrow 0 .
$$

Thus no nonzero combination is a coboundary. Since $k$ is arbitrary, the rank is infinite in every asserted degree. ∎

## AI Usage

OpenAI Dot developed the construction and proof and drafted this note.

## References

1. A. Julien. Relationship between complexity and cohomology. In F. Adiceam et al., [Open Problems and Conjectures Related to the Theory of Mathematical Quasicrystals](https://doi.org/10.1007/s40598-016-0046-6). Arnold Mathematical Journal 2 (2016), 579–592, §2.5.

2. A. Julien. [Complexity as a homeomorphism invariant for tiling spaces](https://doi.org/10.5802/aif.3091). Annales de l'Institut Fourier 67 (2017), 539–577.

3. L. Sadun. [Pattern-equivariant cohomology with integer coefficients](https://arxiv.org/pdf/math/0602066#page=5). Ergodic Theory and Dynamical Systems 27 (2007), 1991–1998.
