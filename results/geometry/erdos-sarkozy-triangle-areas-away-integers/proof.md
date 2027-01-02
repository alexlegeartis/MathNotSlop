Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1800

# Triangle areas uniformly separated from the integers (1993)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First version dated 26 December 2026; revised 2 January 2027.

## Abstract

We answer the infinite existence clause of Erdős and Sárközy’s Problem 1 (1993): for every $0<\varepsilon<1/2$ all triangle areas in an infinite planar sequence can lie more than $\varepsilon$ from the integers. Encoding finite-field skew pairings yields superlogarithmic lower bounds on disk cardinalities; the known Heilbronn bound gives $t(\varepsilon,N)\le N^{12/7+o(1)}$. Sharp finite asymptotics are not claimed.

For $t\in\mathbb R$, let $\|t\|_{\mathbb Z}$ denote the distance to the nearest integer. The ordinary Euclidean area of the triangle with vertices $X,Y,Z\in\mathbb R^2$ is
$$
 A(X,Y,Z)=\tfrac12|\det(X,Y)+\det(Y,Z)+\det(Z,X)|.
$$
The expression without the absolute value is the signed area. Erdős and Sárközy [2], Problem 1, p. 203, ask whether there are a positive $\varepsilon$ and an infinite sequence of planar points such that every triangle formed by three distinct points has area at distance more than $\varepsilon$ from the nearest integer. They also ask for estimates of the largest size $t(\varepsilon,N)$ of such a set in a circle of radius $N$ (the disk bounded by that circle).

Call a set admissible if $\|A(X,Y,Z)\|_{\mathbb Z}>\varepsilon$ for each distinct triple. This means $|A-k|>\varepsilon$ for every integer $k$: a nearest integer is one of $\lfloor A\rfloor,\lfloor A\rfloor+1$. Distance to the integers is invariant under sign and integer translation; an error of magnitude less than $\tau-\varepsilon$ preserves strict $\varepsilon$-separation from distance at least $\tau$.

**Theorem.** An infinite admissible point sequence exists for every $0<\varepsilon<1/2$, and none exists for $\varepsilon\ge1/2$. For $\varepsilon>0$ and $N\ge1$, the maximal cardinality $t(\varepsilon,N)$ is finite and attained. For $0<\varepsilon<1/2$ and all sufficiently large $N$,
$$
 t(\varepsilon,N)\ge c_\varepsilon
   \left(\frac{\log N}{\log\log N}\right)^{\gamma_\varepsilon},
 \qquad \gamma_\varepsilon>1.
$$
In fact for any prime $p\ge7$ with $p\equiv3\pmod4$ and $(p-3)/(2p)>\varepsilon$ one can use $\gamma_\varepsilon=\log p/\log((p+1)/2)$. Thus for $0<\varepsilon<2/7$ the exponent can be taken as $\log7/\log4>7/5$. For every $\delta>0$,
$$
 t(\varepsilon,N)\le K_{\varepsilon,\delta}N^{12/7+\delta}.
$$
If $\varepsilon\ge1/2$ then $t(\varepsilon,N)=2$ for $N\ge1$. These are finite-size estimates, not a sharp growth rate.

**Proof.**

### Infinite construction

Choose an even integer $B\ge4$ with $1/(B-1)<1/2-\varepsilon$. For $i=0,1,\ldots$ set
$$
 Y_i=\sum_{r<i}B^{-(r+1)},\qquad X_i=B^{i+1},
 \qquad P_i=(X_i,Y_i).
$$
Put $y(h)=\sum_{r<h}B^{-(r+1)}$ for $h\ge0$; then $0\le y(h)<1/(B-1)$. Also $X_iY_i$ is an even integer, since every summand is a strictly positive integer power of the even base $B$ (the empty sum is zero). For $i<j$, put $k=j-i-1$. Splitting the sum at $i$ gives
$$
 X_i(Y_j-Y_i)=\sum_{r=0}^{k}B^{-r}=1+y(k),\qquad
 X_j=X_i B^{k+1}.
$$
Consequently
$$
 \det(P_i,P_j)=(1-B^{k+1})X_iY_i+1+y(k),
$$
an even integer plus $1+y(k)$. For $i<j<\ell$ the signed area is therefore an integer plus
$$
 \frac12+\frac{y(j-i-1)+y(\ell-j-1)-y(\ell-i-1)}2.
$$
The correction to the half-integer has absolute value less than $1/(B-1)<1/2-\varepsilon$. Thus the area is separated from every integer by more than $\varepsilon$. All permutations of three distinct indices leave ordinary area unchanged. The abscissae increase strictly, so all points are distinct. The first $n$ points lie in a disk of radius $B^{n+1}+1$ (indeed $B^n+1$ suffices for the zero-based indexing), giving an elementary logarithmic lower bound by taking $n$ of order $\log N$.

### A rank-sized family of modular skew pairings

Choose a prime $p\ge7$ with $p\equiv3\pmod4$ and $\tau=(p-3)/(2p)>\varepsilon$; Dirichlet's theorem in the progression $3\pmod4$ ensures such primes are unbounded. Put $\lambda=(p-1)/2$, $s=\lambda+1=(p+1)/2$. For every positive odd integer $m$ put $q=p^m$. On the finite field $\mathbb F_q$ the quadratic character
$$
 \chi(u,v)=(u-v)^{(q-1)/2}
$$
takes values zero on the diagonal and $\pm1$ off it: each nonzero element to the power $q-1$ is 1. Since $q\equiv3\pmod4$, the exponent is odd, and interchanging $u,v$ negates $\chi$. All its values belong to the prime field $\mathbb F_p$.

The rank of the $q\times q$ matrix with entries $\chi(u,v)$ can be bounded directly by the Frobenius identity:
$$
 \frac{p^m-1}{2}=\lambda\sum_{j=0}^{m-1}p^j,\qquad
 \chi(u,v)=\prod_{j=0}^{m-1}(u^{p^j}-v^{p^j})^\lambda.
$$
Expand each factor by the binomial theorem. Each term is indexed by a word of length $m$ over the $\lambda+1$ possible exponent choices. For each such word, its dependence on $u$ and on $v$ separates. The matrix is therefore a product of two matrices over $\mathbb F_q$ through an indexing space of dimension $s^m$, giving rank at most $s^m$. Including terms whose coefficient vanishes cannot diminish this upper bound.

A matrix over $\mathbb F_p$ of rank $d$ can be multiplied on the left and right by invertible matrices over $\mathbb F_p$ to obtain an identity block of size $d$ and zeros elsewhere. After applying the field embedding entrywise, that identity minor remains, and premultiplication and postmultiplication cannot increase rank. Hence $d$ is at most the rank over $\mathbb F_q$. In particular the prime-field matrix $\chi$ has rank at most $r=s^m$.

Choose a basis of its column space and write $\chi(u,v)=\sum_{i<r}a_i(u)b_i(v)$, padding the factors with zeros if necessary. Since the matrix is skew and 2 is invertible, divide the first factor by 2 and subtract the transpose:
$$
 \chi(u,v)=\sum_{i<r}(a_i(u)b_i(v)-a_i(v)b_i(u)),
$$
where the first factors are now the rescaled ones. Multiplying one block of factors by $\lambda$ gives a skew pairing with off-diagonal entries $\pm\lambda$ in $\mathbb F_p$. This uses $r$ coordinate pairs rather than a symplectic basis of half the rank. The linear algebra and Frobenius expansion yield all required pairings.

For distinct $u,v,w$, the sum of their cyclic pairings is congruent to $d\lambda$ modulo $p$, with $d\in\{1,-1,3,-3\}$. If $S$ is any integer with this residue, write $S=d\lambda+pa$. Then for every integer $k$,
$$
 2(S-pk)=p(d+2a-2k)-d.
$$
The coefficient of $p$ is an odd integer of absolute value at least one, while $|d|\le3$. Consequently
$$
 |S/p-k|\ge\frac{p-3}{2p}=\tau .
$$

### Encoding in the plane

Relabel the rescaled factors $a_i(u),b_i(u)$ and lift each digit to its representative in $\{0,\ldots,p-1\}$. Use indices $i=0,\ldots,r-1$. Choose an integer $L\ge1$ so large that
$$
 \frac{(p-1)^2}{p^2 L}<\frac{\tau-\varepsilon}{3}.
$$
Set $B=p(Lr+1)>p$, so $p$ divides $B$. Define
$$
 X(u)=\sum_{i<r} a_i(u)B^i,\qquad
 Y(u)=\frac{2}{p}\sum_{j<r}b_j(u)B^{-j},\qquad
 P_u=(X(u),Y(u)).
$$
Expansion of a half-determinant gives
$$
 \frac{\det(P_u,P_v)}{2}
 =\sum_{i,j<r}\frac{a_i(u)b_j(v)-a_i(v)b_j(u)}p B^{i-j}.
$$
When $i>j$, the summand is an integer because $B$ is divisible by $p$. The diagonal terms sum to $S_{uv}/p$, where $S_{uv}$ is the integer digit pairing whose residue is precisely the skew pairing in $\mathbb F_p$. For $i<j$ the coefficient in the numerator has absolute value at most $(p-1)^2$. Fixing $i$ and summing the negative powers over $j>i$ bounds the absolute error in that row by $(p-1)^2/[p(B-1)]$. Thus
$$
 \begin{gathered}
 \frac{\det(P_u,P_v)}{2}=Z_{uv}+\frac{S_{uv}}{p}+E_{uv},\
 Z_{uv}\in\mathbb Z,\qquad
 |E_{uv}|\le\frac{(p-1)^2 r}{p(B-1)}
 \le\frac{(p-1)^2}{p^2 L}<\frac{\tau-\varepsilon}{3}.
 \end{gathered}
$$
The middle inequality uses $B-1\ge pLr$.

For distinct $u,v,w$, the signed area is the sum of three cyclic half-determinants. Its integer part is irrelevant; its residue contribution is $(S_{uv}+S_{vw}+S_{wu})/p$, at distance at least $\tau$ from every integer. The error has magnitude less than $\tau-\varepsilon$. Hence ordinary area has distance greater than $\varepsilon$ from the integers. This also proves that all $P_u$ are distinct without needing uniqueness of digit expansions: if two coincide, choose a third distinct index (possible since $q\ge7$), obtaining a forbidden zero-area triangle.

### Radius and finite lower bound

The coordinates are nonnegative. Since $a_i\le B-1$, the geometric sum gives $X(u)\le B^r-1$. Also $Y(u)\le2\sum_{j<r}B^{-j}\le4$ since $B\ge2$. The Euclidean radius is at most their sum, hence at most $B^r+4$. As $r=s^m\ge1$ and $B\le p(L+1)r$, we have
$$
 \begin{aligned}
 B^r+4&\le(5B)^r\
 &\le[5p(L+1)s^m]^r\
 &\le\exp(Cms^m)
 \end{aligned}
$$
with $C=1+\log(5p(L+1))+\log s\ge1$. This holds for every positive odd $m$, and the configuration has $q=p^m$ points.

For $N$ large enough choose the largest positive odd $m$ for which $Cms^m\le\log N$. The increasing left side is unbounded, so
$$
 Cms^m\le\log N<C(m+2)s^{m+2}.
$$
The left inequality implies $m\log s\le\log\log N$. The right inequality and $m+2\le3m$ then give
$$
 \frac{\log N}{\log\log N}<\frac{3Cs^2}{\log s}s^m.
$$
With $\gamma=\log p/\log s>1$, we have $p^m=(s^m)^\gamma$. Raising this inequality to $\gamma$ gives the asserted finite lower bound for all sufficiently large $N$, not merely a subsequence. If $\varepsilon<2/7$, choose $p=7$, $s=4$; then $\gamma=\log7/\log4>7/5$ since $7^5>4^7$.

### Upper estimate and the maximum

For a good configuration in a disk of radius $N$, each triangle has area greater than $\varepsilon$ (take integer zero). Translation to center zero preserves all areas by cancellation in the cyclic determinant, so there is no restriction on the center. Map the disk into $[0,1]^2$ by $(x,y)\mapsto((x+N)/(2N),(y+N)/(2N))$. This is injective and divides all areas by $4N^2$.

For every $\eta>0$, the established theorem of Cohen, Pohoata and Zakharov [1], [Theorem 1.8, p. 4 of arXiv version 2](https://arxiv.org/pdf/2409.07658v2#page=4), gives a triangle among $n\ge3$ distinct points in the unit square of area at most $C_\eta n^{-7/6+\eta}$. The constant can be enlarged to include the finite initial range, since a unit-square triangle has area at most $1/2$. Choose
$$
 \eta=7/6-\frac{2}{12/7+\delta}>0
$$
for a specified $\delta>0$. Applying the theorem after scaling yields
$$
 n\le (4C_\eta/\varepsilon)^{1/(7/6-\eta)} N^{12/7+\delta}.
$$
Absorb sizes $n<3$ into the constant for $N\ge1$. This proves boundedness of the admissible natural-number cardinalities for any fixed $\varepsilon>0$ and $N\ge1$; the family includes the empty configuration. Thus its supremum is a maximum and is attained. Combining the preceding actual witnesses with this definition of $t$ gives the stated finite estimates. The lower witness construction uses no Heilbronn theorem.

Finally, for $\varepsilon\ge1/2$, every real area lies within distance $1/2$ of an integer, so no admissible triple exists. Two distinct points fit in the disk for $N\ge1$, giving $t(\varepsilon,N)=2$. This completes the infinite existence question and establishes the stated finite upper and lower bounds. □

## Related work and scope

Earlier pairwise-distance problems, including Erdős problem 466 and its [related formal proof](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos466.lean), concern two-point distances, not triangle areas. Only metadata of that proof was inspected; it was not used or verified. We use the established Heilbronn bound. Neither sharpness nor firstness is claimed.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/6962174561235e03d8ff310e9aac355c7b331ee7/results/geometry/erdos-sarkozy-triangle-areas-away-integers/lean) verifies actual Euclidean points, areas, integer separation, infinite and all-radius finite lower witnesses and fixed-prime exponents (grade A, no additional theorem parameters). Prime existence uses Mathlib’s arithmetic-progression theorem. The full note (grade B) has one established input: Cohen, Pohoata and Zakharov’s unit-square bound [1], Theorem 1.8, for the upper estimate and attainment. All 19 modules were independently replayed; 21 audited declarations depend only on standard Lean axioms.

## AI Usage

OpenAI Dot developed the constructions and bounds and formalized the results.

## AI Reviewers

A separate OpenAI Dot review checked the proof, source, estimates and upper input, and independently replayed all 19 modules.

## Revision history

The infinite construction uses zero-based indexing. Frobenius expansion and rank-sized column factors replace Lucas counting and the symplectic form. Injectivity follows from zero-area exclusion; radius and inversion estimates are explicit. The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/erdos-sarkozy-triangle-areas-away-integers/note.pdf) remains available.

## References
[1] Alex Cohen, Cosmin Pohoata, and Dmitrii Zakharov. Lower bounds for incidences. *Inventiones Mathematicae*, 240:1045–1118, 2025.
[doi:10.1007/s00222-025-01331-2](https://doi.org/10.1007/s00222-025-01331-2)  [arXiv:2409.07658v2](https://arxiv.org/abs/2409.07658v2)

[2] Paul Erdős and András Sárközy. Some solved and unsolved problems in combinatorial number theory, II. *Colloquium Mathematicum*, 65(2):201–211, 1993.
[doi:10.4064/cm-65-2-201-211](https://doi.org/10.4064/cm-65-2-201-211)
