# The Trapezoid Maximizes the Sum of Vertex Distances in Equilateral Polygons of Fixed Width (2010)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Among convex equilateral polygons with an odd number of marked vertices and unit width, the maximum sum of all pairwise vertex distances is attained by the isosceles trapezoid proposed by Ninin (2010) and Audet–Ninin (2011/2013), with the triangle as the three-vertex case. Equality holds only for this marked trapezoid up to congruence and cyclic relabeling; under the strictly convex convention, the same value is the supremum. The proof bounds the displacement of two monotone boundary chains, applies convex majorization to their projected vertices, and compares the resulting convex functions of the common side length. A uniform estimate handles all sufficiently large odd orders; eight small parameters require only finite exact rational comparisons. This establishes the conjecture beyond the previously reported numerical computations for pentagons, heptagons and nonagons.

## 1. Original question

For a polygon with an odd number of equal sides and a fixed width, the perimeter, diameter and area have a common maximizer: a trapezoid with collinearly subdivided bases. Ninin proposed that the same shape maximizes the sum of all vertex distances in his [doctoral thesis (2010), Conjecture 5.1.10, p. 106 (PDF p. 122)](https://theses.hal.science/tel-00580651). In English translation:

> The sum of distances between all pairs of vertices of any convex equilateral $(2m+1)$-gon of unit width is bounded above by, and attained at, that of the trapezoid $\widehat T_n$.

The same conjecture appears as Conjecture 9 in Section 4, p. 11 of the [revised author manuscript](https://paperzz.com/doc/8868213/equilateral-unit-width-convex-polygons) of [Audet and Ninin (2013)](https://doi.org/10.1007/s10898-011-9780-4), published online in September 2011. Figure 5.1 of the thesis and Figure 1 of the manuscript specify the trapezoid. The [earlier June 2010 report](https://www.gerad.ca/Charles.Audet/PUB/largeur_GERAD.pdf) states the perimeter, diameter and area results but does not contain this fourth conjecture. The revised manuscript explicitly permits internal angles equal to $\pi$ between consecutive sides, so collinear marked points along a base are counted as vertices. We prove the conjecture in that convention, as well as the corresponding sharp supremum if collinear subdivisions are forbidden.

## 2. Statement

Let $n=2m+1$, $m\ge1$. The width is the minimum separation of parallel supporting lines. Let $S$ sum the Euclidean distances over all unordered pairs of the $n$ cyclically marked vertices. Put $c_*=2/\sqrt3$. The proposed marked polygon $T_m$ has rows

$$
(jc_*,0),\quad 0\le j\le m;\qquad
((i-\tfrac12)c_*,1),\quad 1\le i\le m .
$$

This is a trapezoid for $m\ge2$ and an equilateral triangle for $m=1$. Every marked side has length $c_*$. It has width one, since it is in the indicated strip and contains an equilateral triangle of altitude one.

**Theorem.** Every convex equilateral $n$-gon of width one satisfies $S\le S(T_m)$, with equality only for the marked $T_m$ up to congruence and cyclic rotation or reversal of the marks. The maximum is

$$
S_*=c_*A_m+G_m(c_*,0),\quad A_m=\frac{m(m+1)(2m+1)}6,
$$

$$
G_m(c,d)=\sum_{i=1}^m\sum_{j=0}^m\sqrt{1+[c(i-j-\tfrac12)+d]^2}.
\tag{1}
$$

The quantity $A_m$ sums the within-row integer index differences; $G_m(c_*,0)$ is the between-row distance sum. The case $m=1$ is immediate. Henceforth $m\ge2$. Place a competitor of side length $c>0$ between horizontal support lines $y=0,1$ realizing the width.

## 3. Horizontal deficits for $c>1$

There are no vertical edges, hence unique leftmost and rightmost vertices. The boundary consists of two strictly $x$-monotone chains between them. The upper and lower graphs are respectively concave and convex, each with vertical variation at most $2$. Reflect if necessary so the upper chain is longer, with $q\ge p$ edges; let $X$ be the common horizontal span. Put

$$
d_c(t)=c-\sqrt{c^2-t^2},\qquad s=\sqrt{c^2-1},\qquad 0\le t\le1 .
$$

This is the horizontal deficit of an edge with absolute vertical change $t$. Convexity, $d_c(0)=0$ and $d_c(1)=c-s$ imply $d_c(t)\le(c-s)t$. Each chain's total deficit is at most $2(c-s)$. Since $X\le pc$, the longer chain deficit is at least $(q-p)c$. The odd integer $q-p$ is positive, and $2(c-s)<2c$, so $q=m+1,p=m$. Writing $B=mc-X$ for the shorter deficit, the longer deficit is $c+B$ and

$$
0\le B\le c-2s=:D,\qquad c\le c_* .
\tag{2}
$$

The last inequality recovers the known perimeter bound of Audet and Ninin.

Let $t_1,t_q$ be the first and last signed vertical increments of the upper chain. They have opposite signs, with $t_1>0>t_q$: otherwise total variation is at most one, giving deficit at most $c-s<c$. Concavity and the strictly increasing slope function $t/\sqrt{c^2-t^2}$ imply nonincreasing signed increments. The positive increments sum to at most one, as do the absolute negative increments. Because $d_c(t)/t$ is nondecreasing, the total positive-edge deficit is at most $d_c(t_1)/t_1$, while the negative-edge deficit is at most $c-s$. Their combined deficit is at least $c$, so $d_c(t_1)/t_1\ge s$. Similarly $d_c(|t_q|)/|t_q|\ge s$. The ratio equals $t/(c+\sqrt{c^2-t^2})$, strictly increasing in $t$, and takes the value $s$ at $t=2cs/(1+s^2)=2s/c$ (here $s\le1/\sqrt3$). Hence

$$
t_1,|t_q|\ge2s/c,\qquad
d_c(t_1),d_c(|t_q|)\ge2s^2/c=:\alpha .
\tag{3}
$$

Set the left endpoint's $x$-coordinate to zero. The shorter chain's coordinates are $u_j=jc-B_j$ for $0\le j\le m$; the longer chain's internal coordinates are $v_i=ic-C_i$, $1\le i\le m$. Cumulative deficits satisfy $0\le B_j\le B$ and $\alpha\le C_i\le c+B-\alpha$. The difference $\Delta$ of the two arithmetic mean coordinates consequently obeys

$$
\Delta=c/2-\overline C+\overline B,\quad
|\Delta|\le c/2+B-\alpha
\le E(c):=2/c-c/2-2\sqrt{c^2-1}.
\tag{4}
$$

The function $E$ is nonnegative, decreasing and convex on $[1,c_*]$, with $E(1)=3/2$, $E(c_*)=0$. Indeed $E'(c)=-2/c^2-1/2-2c/\sqrt{c^2-1}<0$ and $E''(c)=4/c^3+2/(c^2-1)^{3/2}>0$ for $c>1$.

## 4. Majorization and the large-side comparison

Within each of the two lists, pairwise distances at index difference $k$ are at most $kc$ by the triangle inequality. These contribute at most $cA_m$. Between the lists, each distance is at most $\phi(v_i-u_j)$, where $\phi(x)=\sqrt{1+x^2}$ is convex.

For any sorted $a_1\le\cdots\le a_k$ with consecutive gaps at most $c$, the grid $g_i=\bar a+c(i-(k+1)/2)$ majorizes $(a_i)$. Indeed $a_i-g_i$ is nonincreasing and sums to zero, so the sum over its largest-index $r$ entries is nonpositive; these are the partial-sum inequalities for majorization. Thus the sum of any convex function over $(a_i)$ is bounded by the sum over the grid. Both coordinate lists meet the gap condition. Replace $(v_i)$ by its centered grid using the convex function $\sum_j\phi(v-u_j)$, then $(u_j)$ using the analogous function of $u$. The mean offset $\Delta$ is preserved, and hence

$$
S\le cA_m+G_m(c,\Delta)\le cA_m+G_m(c,E(c)).
\tag{5}
$$

Here $G_m$ is jointly convex in $(c,d)$, as a sum of norms of affine vectors. It is even in $d$, by replacing $i$ with $m+1-i$, $j$ with $m-j$, and therefore increases with $|d|$.

For $1\le C<c_*$, choose $e_C\ge E(C)$. By convexity of $E$ and joint convexity of $G_m$,

$$
\begin{aligned}
S&\le cA_m+G_m\left(c,e_C\frac{c_*-c}{c_*-C}\right)\\
&\le\frac{c_*-c}{c_*-C}\big[CA_m+G_m(C,e_C)\big]
+\frac{c-C}{c_*-C}S_* .
\end{aligned}
\tag{6}
$$

This holds for $1<c\le c_*$ and $c\ge C$. For $m=2,3$ use $C=21/20$, $e_C=37/50$, since $E(C)=40/21-21/40-\sqrt{41}/10<37/50$ using $\sqrt{41}>32/5$. For $4\le m\le8$ take $C=1,e_C=3/2$. Section 6 gives the strict endpoint comparisons.

For $m\ge9$ we use a uniform bound instead. At fixed $i$, the arguments of the second offset derivative of $G_m$ form a lattice segment of spacing $c>1$. Split the arguments by sign, counting zero only once. The ordered absolute distances on each half are at least $0,c,2c,\ldots$. For $g(x)=(1+x^2)^{-3/2}$ the sum on a half is at most $g(0)+c^{-1}\int_0^\infty g(t)\,dt=1+1/c<2$. Thus

$$
\partial_d^2G_m(c,d)=\sum_{i,j}[1+(c(i-j-\tfrac12)+d)^2]^{-3/2}\le4m.
\tag{7}
$$

Evenness and Taylor's integral bound give $G_m(c,E(c))\le G_m(c,0)+2mE(c)^2$. Also $G_m(c,0)\le G_m(c_*,0)$. For $d_0=c_*-c>0$, the chord of $E$ from $1$ to $c_*$ yields

$$
2E(c)^2/d_0\le9/[2(c_*-1)]<30
$$

since $c_*-1>3/20$. As $A_m/m=(m+1)(2m+1)/6\ge190/6>30$ for $m\ge9$, we have

$$
S\le S_*-d_0A_m+2mE(c)^2<S_*\qquad(1<c<c_*).
\tag{8}
$$

## 5. Small side lengths

Suppose $c\le C$, with $C=21/20$ for $m=2,3$ and $C=1$ otherwise. Label the vertices cyclically as $(x_i,y_i)$, with $x_0=0$ and $x_n=x_0$. Relax to the product polytope

$$
|d_i|\le C,\quad d_i=x_{i+1}-x_i,\quad\sum_i d_i=0,\qquad y_i\in[0,1].
$$

Dropping convexity and the relation between horizontal and vertical increments only enlarges the feasible set. The objective remains convex in these variables, hence its maximum on this compact polytope is attained at a vertex. There at most one increment is unsaturated, since two interior increments could be perturbed oppositely. Odd $n$ excludes all increments saturated; the saturated sum is an even multiple of $C$, so exactly $m$ increments are $+C$, $m$ are $-C$, and one is zero. Heights are binary.

Translate the horizontal minimum to zero. The span is $kC$ for $1\le k\le m$. In units of $C$, the walk visits every intermediate level twice or more, by taking the two complementary paths between a minimum and a maximum. Hence it contains the mandatory level multiset of multiplicities $(1,2,\ldots,2,1)$, plus $r=n-2k$ extra points, where $r$ is positive and odd.

Let $H$ be the horizontal distance sum in units of $C$. By convexity in each extra point's coordinate, move the extra points one at a time to endpoints without decreasing $H$. The mandatory multiset contributes $(2k^3+k)/3$, by summing $(2j+1)(2k-2j-1)$ over $0\le j<k$. An extra endpoint point contributes $k^2$ to its distances from the mandatory points; distances among the extras contribute at most $k(r^2-1)/4$. Thus

$$
H\le M(k):=(2k^3+k)/3+rk^2+k(r^2-1)/4
=k(n^2/4+1/12)-k^3/3 .
\tag{9}
$$

This polynomial is strictly increasing on $[1,m]$, since its derivative is $n^2/4+1/12-k^2>0$ there, and $M(m)=2A_m$. With binary heights, pairs on the same row have no excess over the horizontal component. Each cross-row pair has excess $b(t)=\sqrt{1+t^2}-t\le1$, decreasing in $t$; there are at most $m(m+1)$ such pairs. Hence for $C=1$,

$$
S\le 2A_m+m(m+1).
\tag{10}
$$

For $m\ge10$ this is strictly less than $S_*$: the horizontal distance sum on $T_m$ alone is $2c_*A_m$ (the equally spaced grid $0,c_*/2,\ldots,mc_*$), and

$$
(c_*-1)2A_m=(c_*-1)m(m+1)(2m+1)/3>m(m+1).
$$

The inequality uses $c_*-1>3/20$. For $m=7,8,9$ use the exact finite comparisons in Section 6.

For $2\le m\le6$, use the stronger estimate for cross-row pairs with nonzero horizontal separation, whose excess is at most $b(C)$. If $a_\ell$ is the actual multiplicity of horizontal level $\ell$, equal-level cross-row pairs number at most $\sum_\ell\lfloor a_\ell^2/4\rfloor$. With the mandatory multiplicities plus $r$ extras, the maximum sum of squares is achieved by adding all extras to a largest mandatory level, by convexity. It is $(r+1)^2+1$ for $k=1$ and $4k-2+4r+r^2$ otherwise. Therefore put

$$
L_{\max}(k)=\min\left\{m(m+1),
\begin{cases}
\lfloor((r+1)^2+1)/4\rfloor,&k=1,\\
\lfloor(4k-2+4r+r^2)/4\rfloor,&k\ge2.
\end{cases}\right\}.
$$

With $b_C\in[b(C),1)$ the relaxed objective satisfies

$$
S\le CM(k)+b_Cm(m+1)+(1-b_C)L_{\max}(k).
\tag{11}
$$

Use $b_C=2/5$ for $C=21/20$, because $\sqrt{1+C^2}=29/20$, and $b_C=5/12>\sqrt2-1$ for $C=1$. Maximizing (11) over $1\le k\le m$ bounds the original objective, regardless of coinciding original coordinates or vertical edges.

## 6. Exact finite comparisons

Put $D_0=10^6$. For a nonnegative rational $u=A/B$, let $R(u)$ be the unique nonnegative integer with

$$
R(u)^2\le\lfloor D_0^2 A/B\rfloor<(R(u)+1)^2.
$$

Then $L(u)=R(u)/D_0\le\sqrt u<H(u)=(R(u)+1)/D_0$. Write

$$
T_{\mathrm{lo}}(m)=A_mL(4/3)+\sum_{i=1}^m\sum_{j=0}^mL\left(\frac{3+(2i-2j-1)^2}{3}\right),
$$

$$
U_{\mathrm{hi}}(m)=C A_m+\sum_{i=1}^m\sum_{j=0}^m H\left(1+[C(2i-2j-1)/2+e_C]^2\right),
$$

where $C,e_C$ are given in Section 4, and $U_{\mathrm{hi}}$ is needed only for $m\le8$. Let $R_{\mathrm{hi}}$ be the maximum in (11) for $m\le6$ and the value in (10) for $m=7,8,9$. The table gives respectively $\lfloor10^6T_{\mathrm{lo}}\rfloor$, $\lceil10^6U_{\mathrm{hi}}\rceil$, $\lceil10^6R_{\mathrm{hi}}\rceil$.

| $m$ | Target lower | High-side upper | Small-side upper |
|---:|---:|---:|---:|
| 2 | 14392300 | 14345275 | 14100000 |
| 3 | 37204100 | 35899451 | 36000000 |
| 4 | 76425462 | 75497693 | 70666667 |
| 5 | 136622128 | 130427703 | 125416667 |
| 6 | 222378694 | 207551887 | 203000000 |
| 7 | 338290114 | 310837349 | 336000000 |
| 8 | 488957628 | 444260960 | 480000000 |
| 9 | 678986572 | — | 660000000 |

These exact integers follow by the displayed integer-square tests and rational sums. Every upper integer is strictly smaller than the target lower integer. The endpoint comparison (6), the uniform estimate (8) and the small-side bounds prove strict $S<S_*$ for all $c<c_*$.

## 7. Equality and strict convexity

By (2), any remaining equality candidate has $c=c_*$. Then $s=c_*/2$, $B=0$ and $\alpha=c_*/2$. The shorter chain is horizontal, and the first and last longer-chain deficits exhaust its total deficit $c_*$. They are both $c_*/2$, with opposite vertical increments of absolute value one. All other deficits are zero, so the two rows are precisely $T_m$, up to translation and possible reflection. This geometry at maximal common side length was already established in Audet–Ninin's perimeter theorem. It attains $S_*$, and the strict comparisons exclude every other side length.

For the strict convention, take unit edges with bottom-block directions $\epsilon(j-(m-1)/2)$, $0\le j<m$, and top-block directions $\pi+\epsilon(j-(m-2)/2)$, $0\le j<m-1$. The block sums are horizontal, of respective positive magnitudes $B_\epsilon\to m$, $T_\epsilon\to m-1$. Insert two unit slants of directions $\pi-\beta_\epsilon,\pi+\beta_\epsilon$ with $\cos\beta_\epsilon=(B_\epsilon-T_\epsilon)/2$. Their opposite vertical components cancel and their horizontal sum closes the walk. Since $\beta_\epsilon\to\pi/3$, all cyclic direction increments of the walk (bottom, first slant, top, second slant) are strictly between 0 and $\pi$ for small positive $\epsilon$. For each directed edge, cross products with subsequent edges are first nonnegative and then nonpositive. Closure gives total zero, and the first and last such terms are strictly positive and strictly negative respectively. Thus every nonincident vertex lies strictly to its left, establishing strict convexity.

These unit-sided polygons converge to the marked trapezoid of height $\sqrt3/2$. Width is continuous because the support function converges uniformly and width is its directional minimum. Rescale by reciprocal width to obtain strictly convex equilateral unit-width polygons approaching $T_m$. Hence the bound is the sharp supremum in the strict convention, unattained for $m\ge2$.

This proves both formulations of the conjecture.

## 8. Related Work

[Audet and Ninin (2013)](https://doi.org/10.1007/s10898-011-9780-4) established the sharp perimeter bound, including the trapezoidal equality case (Lemma 3 and Theorem 4 of their revised manuscript), and also solved the corresponding diameter and area problems (Corollary 5 and Theorem 8). Their Section 4 formulates a nonconvex optimization problem in a strip of height one and reports numerical solutions for $n=5,7,9$ to within $10^{-10}$. We recover their side-length bound and equality geometry in Sections 3 and 7; these are not new extremal results. The additional step is a strict upper bound on the sum of all vertex distances for every smaller common side length. In particular, our proof does not infer optimality for that sum from optimality for the perimeter, diameter or area.

The study of related finite extremal problems for planar polygons includes the determination by [Audet, Guillou, Hansen, Messine and Perron (2011)](https://doi.org/10.1007/s10898-010-9572-2) of the unit-diameter hexagon and heptagon maximizing the same distance objective, with a different normalization. The survey of [Fejes Tóth (2023), Section 3 of the arXiv version, p. 5](https://arxiv.org/pdf/2202.09920v1#page=5) ([DOI](https://doi.org/10.1007/978-3-031-21800-2_9)) records the three earlier unit-width extrema of Audet and Ninin, not the fourth conjecture. The argument here concerns precisely the distance sum at unit width and equilateral side lengths, for every odd number of marked vertices.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the original question, the complete proof, the exact finite comparisons and the relevant prior work.
