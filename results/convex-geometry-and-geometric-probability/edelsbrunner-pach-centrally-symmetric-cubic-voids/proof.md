# Cubic voids from translates of a centrally symmetric body (2023)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 26 December 2026 · Revised 31 December 2026

## Abstract

We prove that there is a fixed centrally symmetric convex body $K\subset\mathbb R^3$ such that, for every $N\ge128$, some union of $N$ translates of $K$ has at least $N^3/128$ bounded complementary components. This answers a question of Edelsbrunner and Pach (2023).

A *void* is a bounded connected component of the complement of a union.
Aronov, Cheong, Dobbins and Goaoc [1] constructed a single convex body
in $\mathbb R^3$ whose $N$ translates can enclose $\Omega(N^3)$ voids.
Edelsbrunner and Pach [3, p. 598] asked whether one can also require
central symmetry. We prove that this is possible and give explicit bounds.

**Theorem 1.** There is a compact convex body $K\subset\mathbb R^3$ with nonempty interior,
symmetric about $(0,-50,0)$, such that for every $N\ge128$ some $N$ distinct
translates of $K$ enclose between $N^3/128$ and $N^3$ voids.

As in [1], we use three families of translates. Call a triple
*mixed* if it has one member from each family. Every mixed triple
will have nonempty intersection, and no fourth translate will meet
*any part* of that intersection. This gives cubically many maximal
triangles in the nerve, while the number of edges is only quadratic.

To achieve this with central symmetry, we use two opposite faces of the same
body. Where two translates touch, the faces confine $x$ to an interval
that identifies the scale. A third translate selects a narrow strip
inside that interval. The faces taper so rapidly that the height $z$
then determines the remaining translate.

## One body for all scales

For $s=2^{-r}$, $r=0,1,\ldots$, put $D_s(x,y,z)=s^2-y-2sx$.
The plane $D_s=0$ is tangent to the parabolic cylinder $y=-x^2$ along $x=s$.
Let $G$ be cut out at all scales by

$$
 D_s\ge0,\quad z\le D_s,\quad -z\le D_s+\tfrac18s^4(x-s),
 \quad s|x-s+z-2|\le8(D_s+4-4z).
\tag{1}
$$

On $D_s=0$ the first three inequalities give the taper
$-s^4(x-s)/8\le z\le0$. The last inequality will select the strip.
Indeed, on $D_s=4-4u$ its right side vanishes at $z=2-u$, forcing $x=s+u$.

Reflect about $(0,-50,0)$ by $\sigma(x,y,z)=(-x,-100-y,-z)$ and set

$$
 K=G\cap\sigma(G)\cap([-4,4]\times[-110,10]\times[-4,4]).
$$

Thus $K$ is a bounded intersection of closed halfspaces (the absolute value
gives two). It is compact, convex and invariant under $\sigma$.
In the box, $y\le-42$ gives $D_s\ge34$, enough for all of (1).
Thus the reflected inequalities hold automatically for $y\ge-58$,
and $K$ contains a neighborhood of its center.

The next lemma gives a test for membership in $K$ at a single scale.

**Lemma 1.** Let $s=2^{-r}$ as above and let $0\le u\le s/8$, $0\le d\le4$, $-4\le z\le d$.
Then

$$
 P_s(u,d,z)=(s+u,-s^2-2su-d,z)
$$

lies in $K$ if $-z\le d+s^4u/8$ and $|u+z-2|\le8(d+4-4z)$.

*Proof.* The point lies in the box with $y\ge-58$. For any scale $t$,

$$
 D_t(P_s(u,d,z))=d+E,\qquad E=(s-t)^2+2(s-t)u.
$$

We must allow for both the shift of the strip and the change in the taper.

$$
 8E\ge t|s-t|,\qquad 8E+t^4(s+u-t)\ge s^4u.
$$

Both are equalities for $t=s$. If $t\le s/2$, then $8E\ge2s^2$,
$t^4(s+u-t)\ge0$ and $t|s-t|,s^4u\le s^2$.
In the remaining case $t\ge2s$. Put $v=t-s\ge t/2$. Since $2u\le v/4$,
we have $8E\ge6v^2\ge3tv$, while $t^4v\le tv$ and $s^4u\le tv$.

In particular $E\ge0$, so $D_t\ge d\ge z$. The second estimate gives
$-z\le D_t+t^4(s+u-t)/8$. For the last inequality in (1) use
$t|s-t+u+z-2|\le8E+|u+z-2|$. ∎

## Placing the translates

Fix $N\ge128$. We prepare $N$ candidates in each family and later select
$N$ in total. For $0\le i,j,k<N$, use scales $s_k=R\,2^{-k}$, horizontal
positions $u_j=j\delta$ and heights $z_i=-ib$. Choose $R=2^{-n}$ with
$n\ge N$ and $NR\le1/100$, so $R^2\le s_k\le R$.

Let $H$ be the total depth available for the contacts.
At every scale $s=s_k$ we want the positions to fit inside the taper,
and the $N$ heights to fit within that depth.

$$
 N\delta\le s/16,\qquad Nb\le H\le s^5/128.
\tag{2}
$$

In a mixed intersection we shall have $|x-s-u_j|\le33H/s$. A bound
below $\delta/2$ determines $j$ and gives $x-s<N\delta$. The taper
there must be thinner than the spacing $b$ of the heights. Thus we want

$$
 33H/s<\delta/2,\qquad s^4N\delta/8<b.
\tag{3}
$$

Since $s\ge R^2$, we may take $H$ of order $R^{10}$ and $\delta$ of order
$H/R^2$. The bound $s\le R$ then leaves room for $b$ of order $R^3\delta$. Specifically, set

$$
 \delta=R^8/100,\qquad H=R^2\delta/100,\qquad b=R^3\delta/20.
$$

Indeed $N\delta\le R^7/10^4$, $H=R^{10}/10^4$ and $Nb/H=5NR$.
The two ratios in (3) satisfy $33H/(s\delta)\le33/100$ and $s^4N\delta/(8b)\le5NR/2$.

For $s=s_k$, define $A_i,B_j,C_k$ by translating $K$ by the respective vectors

$$
 \alpha_i=(0,0,z_i),\quad \beta_j=(0,4-4u_j,-2+u_j),\quad
 \gamma_k=(17s/8,100-9s^2/4,-H).
$$

The second coordinates separate the families. The shifts within each family are distinct.

**Lemma 2.** For $s=s_k$, the point $P_s(u_j,0,z_i)$ lies in $A_i\cap B_j\cap C_k$.
Every point of this intersection determines $k$, $j$ and $i$ uniquely.

*Proof.* Subtracting $\alpha_i,\beta_j,\gamma_k$ from the proposed point gives, respectively,

$$
 P_s(u_j,0,0),\quad P_s(u_j,4-4u_j,2-u_j+z_i),\quad
 \sigma P_s(s/8-u_j,0,-H-z_i).
$$

Apply Lemma 1 and (2). For the middle point the last
test reads $|z_i|\le-32z_i$. For the reflected point the available depth
is $s^4(s/8-u_j)/8\ge s^5/128\ge H$.

Now take *any* point $p=(x,y,z)$ in the intersection.
Since $D_s(p-\alpha_i)=D_s(p)$ and $D_s(\sigma(p-\gamma_k))=-D_s(p)$
are both nonnegative, $D_s(p)=0$. The two tapers therefore give

$$
 0\le z_i-z\le s^4(x-s)/8,\qquad
 0\le H+z\le s^4(s+s/8-x)/8.
$$

Hence $s\le x\le9s/8$ and $-H\le z\le z_i\le0$.
These intervals for $x$ are disjoint across scales, fixing $k$.

Next $D_s(p-\beta_j)=4-4u_j$. The last inequality in (1) becomes
$s|x-s-u_j+z|\le-32z$. Since $-H\le z\le0$, we get $|x-s-u_j|\le 33H/s<\delta/2$ by (3).
Thus $j$ is unique and $x-s<(N-1)\delta+\delta/2<N\delta$.
Finally $z_i$ lies in $[z,z+s^4(x-s)/8]$, an interval of length
less than $b$ by (3). This fixes $i$. ∎

## Counting voids

*Proof of Theorem 1.* Let $m=\lfloor N/3\rfloor$. Use $A_i$ for $i<m$, $B_j$ for
$m\le j<2m$ and $C_k$ for $2m\le k<N$. The nerve $\mathcal N$
has one vertex per translate and a simplex for each subfamily with
nonempty intersection. Every mixed triple gives a triangle. If a fourth
translate met the intersection, replacing the member of its family would
give two mixed triples through the same point, contrary to Lemma 2.

Take the $m^3$ mixed triangles with $k<3m$. Each assignment of bits to
them, extended by zero, is a $2$-cocycle over $\mathbb F_2$, since no
tetrahedron contains any of them. These cocycles form a space of
dimension $m^3$. The space of coboundaries has dimension at most the
number of edges, and the degree-two cochain space has dimension at most $N^3$.
Thus

$$
 m^3-N^2\le\dim H^2(\mathcal N;\mathbb F_2)\le N^3.
$$

Write $U$ for the union of the chosen translates. It is compact and locally
contractible. A sufficiently small ball about any point of $U$ misses
all translates not containing that point, so its intersection with $U$
is star-shaped. The nerve theorem for closed convex covers
[2, Theorem 3.9] and Alexander duality [4, Theorem 3.1] give

$$
 H^2(\mathcal N;\mathbb F_2)\cong H^2(U;\mathbb F_2)
 \cong \widetilde H_0(\mathbb R^3\setminus U;\mathbb F_2).
$$

The components of the open complement are path connected. Exactly one
is unbounded, since the exterior of a ball containing $U$ is connected.
Thus reduced $H_0$ has dimension $h$, the number of voids. Compare
[1, §5, Lemma 7], where the coefficients are real and the
unbounded component is included.

Since $m\ge N/4$ and $N\ge128$, we have $N^3/128\le N^3/64-N^2\le h\le N^3$. ∎

## Verification

The Lean formalization[^lean] verifies the construction and both bounds in Theorem 1.
Its only external mathematical input is the void-count formula derived above
from the nerve theorem and Alexander duality. For any finite family of
nonempty compact convex sets in $\mathbb R^3$, the union has finitely many
voids, say $h$. Choosing a basis of $H^2(\mathcal N;\mathbb F_2)$ identifies
the classes of $2$-cocycles modulo coboundaries with the $h$-bit strings.
Lean obtains both bounds by counting bit strings.

[^lean]: [github.com/alexlegeartis/MathNotSlop/tree/7bd2a456c923](https://github.com/alexlegeartis/MathNotSlop/tree/7bd2a456c9232c18fdf99132f87a8909026c0a8a/results/convex-geometry-and-geometric-probability/edelsbrunner-pach-centrally-symmetric-cubic-voids/lean)

## AI Usage

OpenAI Dot developed the construction, wrote the proof and formalized it in Lean.

## AI Reviewers

An independent AI reviewer compared the formal statement with the original question and checked the use of both topological theorems.

## Revision history

We replaced the [original convex hull construction](https://github.com/alexlegeartis/MathNotSlop/blob/27cb6dcf39eda737018e4a1293ba92a6de3f259c/results/convex-geometry-and-geometric-probability/edelsbrunner-pach-centrally-symmetric-cubic-voids/note.pdf) with an intersection of halfspaces, made the bounds explicit and added a Lean formalization.

## References

[1] Boris Aronov, Otfried Cheong, Michael Gene Dobbins, and Xavier Goaoc. The number of holes in the union of translates of a convex set in three dimensions. *Discrete & Computational Geometry*, 57(1):104–124, 2017.<br>
[doi:10.1007/s00454-016-9820-4](https://doi.org/10.1007/s00454-016-9820-4) [arXiv:1502.01779v1](https://arxiv.org/abs/1502.01779v1)

[2] Ulrich Bauer, Michael Kerber, Fabian Roll, and Alexander Rolle. A unified view on the functorial nerve theorem and its variations. *Expositiones Mathematicae*, 41(4):125503, 2023.<br>
[doi:10.1016/j.exmath.2023.04.005](https://doi.org/10.1016/j.exmath.2023.04.005) [arXiv:2203.03571v6](https://arxiv.org/abs/2203.03571v6)

[3] Herbert Edelsbrunner and János Pach. Maximum Betti numbers of Čech complexes. *Discrete & Computational Geometry*, 75(2):597–624, 2026.<br>
[doi:10.1007/s00454-025-00796-5](https://doi.org/10.1007/s00454-025-00796-5) [arXiv:2310.14801v1](https://arxiv.org/abs/2310.14801v1)

[4] Sara Kališnik. Alexander duality for parametrized homology. *Homology, Homotopy and Applications*, 15(2):227–243, 2013.<br>
[doi:10.4310/HHA.2013.v15.n2.a14](https://doi.org/10.4310/HHA.2013.v15.n2.a14) [arXiv:1303.1591v2](https://arxiv.org/abs/1303.1591v2)
