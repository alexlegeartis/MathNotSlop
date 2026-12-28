# An asymptotic gap for equal-area rectangular dissections (1988)

Alexey Kravatskiy · 28 December 2026

Research led by OpenAI Dot

## Abstract

We refute Conjecture 2.5 of Boros and Füredi on the number of rectangular dissections of a square with prescribed areas. For equal areas, let $f(n)$ count geometrically distinct dissections into $n$ rectangles and $M_n$ count the feasible types of order $n$ defined in the original paper. We show that $M_n-f(n)\ge M_{n-4}$ for every $n\ge5$, and hence $\limsup f(n)/M_n\le4095/4096$. The argument uses a band of four rectangles at the top of the square to produce unavoidable coincidences between feasible types.



## The question

A dissection of the unit square $U=[0,1]^2$ is a finite collection of positive-area rectangles, with sides parallel to those of $U$, whose interiors are disjoint and whose union is $U$. Dissections are counted geometrically, without identifying rotations or reflections.

For a multiset $W$ of $n$ positive numbers summing to one, let $f(W)$ denote the number of dissections having precisely those rectangle areas. Write $n_1,\ldots,n_s$ for the multiplicities of the distinct numbers in $W$ and $f(n)$ for the count when all areas equal $1/n$. Boros and Füredi [1] introduce
$$
 M_n=\frac{2}{n(n+1)^2}
 \sum_{i=1}^{n}\binom{n+1}{i-1}\binom{n+1}{i}\binom{n+1}{i+1}.
$$
Their Conjecture 2.5, p. 272, reads:
> If $n\to\infty$ then
> $$
>  f(W)=(1-o(1))\binom{n}{n_1,\ldots,n_s}M_n
> $$
> for every collections $W$.

They specifically expect $f(n)=(1-o(1))M_n$. Proposition 2.2 of the same paper gives

$$
\tag{1}
 M_n=\left(\frac{32}{\pi\sqrt{3}}+o(1)\right)\frac{8^n}{n^4}.
$$


**Theorem.** For every $n\ge5$,

$$
\tag{2}
 M_n-f(n)\ge M_{n-4}.
$$

In particular,
$$
 \limsup_{n\to\infty}\frac{f(n)}{M_n}\le\frac{4095}{4096}<1 .
$$
Thus Conjecture 2.5 is false, already for equal areas.



## Feasible types and their equal-area realizations

We use exactly the notion of feasible type from [1], Section 3. At the lower-left corner of every rectangle other than the one containing $(0,0)$, choose a direction $e$ equal to $(1,0)$ or $(0,1)$. If all four coordinate directions occur along rectangle boundaries at that corner, either choice is allowed. Otherwise the direction is opposite to the missing one. The selected initial segment is the open segment in that direction with length equal to the smallest side length in the dissection. The rectangle's base segment is the maximal interior boundary segment starting at its lower-left corner that does not meet another rectangle's selected initial segment. The authors show that the base segments form a decomposition of the interior rectangle boundaries.

The canonical labeling $R_1,\ldots,R_n$ is determined by these base segments, starting with the upper-right rectangle as $R_n$: the next rectangle is the remaining one meeting the final part of the preceding base segment. For each $i\ge2$, let $T_i$ be the set of indices $j<i$ of rectangles meeting the base segment of $R_i$. The resulting sequence $(e_i,T_i)_{i=2}^{n}$ is a feasible type. The same geometric dissection may have more than one type because its four-way crossings permit a choice of base direction.

Theorem 3.3 of [1] counts precisely $M_n$ feasible types of order $n$. By Theorem 3.4, for each such type and each ordered positive area vector of total area one, there is a unique dissection with that type and those areas, in its canonical labeling. Thus at equal areas, the types map onto all geometric dissections counted by $f(n)$.

For an equal-area dissection $D$, let $t(D)$ be its number of feasible types. The preceding two theorems give the exact identity

$$
\tag{3}
 M_n-f(n)=\sum_D(t(D)-1),
$$

where the sum is over all equal-area dissections into $n$ rectangles. The proof of Proposition 6.1 in [1], p. 280, already links multiple feasible types to four-way crossings. We show that the aggregate multiplicity in (3) is asymptotically unavoidable.

## A four-rectangle band

Fix $n\ge5$ and put $h=(n-4)/n$. Compress any equal-area dissection into $n-4$ rectangles by the map $(x,y)\mapsto(x,hy)$. Its rectangles fill the strip $[0,1]\times[0,h]$ and have area $1/n$. Add the four rectangles
$$
 I\times J,\quad
 I\in\{[0,1/2],[1/2,1]\},\quad
 J\in\{[h,h+2/n],[h+2/n,1]\}.
$$
They also have area $1/n$ and fill the remaining strip. The original dissection is recovered by restricting to the lower strip and reversing the compression, so this construction is injective on geometric dissections.

The point $(1/2,h+2/n)$ is a four-way crossing and is the lower-left corner of the upper-right rectangle $R_n$. Its base direction can be chosen either horizontally or vertically. The two resulting feasible types differ in $e_n$, regardless of any changes to their other entries. Hence every dissection produced by the construction has $t(D)\ge2$. By (3),

$$
\tag{4}
 M_n-f(n)\ge f(n-4).
$$


This already disproves the conjecture. If $f(n)/M_n\to1$, then division of (4) by $M_n$ and use of (1) give a left-hand side tending to zero and a right-hand side tending to $8^{-4}>0$.

## Counting types in the band construction

To obtain (2), we count smaller feasible types rather than just smaller geometric dissections. We need the deletion operation in Lemma 4.1 of [1], p. 274: moving the base wall of the upper-right rectangle $R_n$ in the perpendicular direction and extending the adjoining rectangles indexed by $T_n$ deletes $R_n$. The resulting dissection has the prefix type $(e_i,T_i)_{i=2}^{n-1}$.

Set $m=n-4$. Take an arbitrary feasible type $S$ of order $m$. Realize it at equal areas $1/m$ by Theorem 3.4, together with its base-direction choices. Compress this dissection as above and add the four top-band rectangles. Retain the original direction choices on all the lower-strip rectangles; their lower-left corners lie strictly below $h$, so their local boundary directions are unchanged. On the four band tiles choose the base directions as follows:
$$
\begin{array}{c|cc}
 &\text{left}&\text{right}\\ \hline
 \text{upper row}&(1,0)&(0,1)\\
 \text{lower row}&(1,0)&(0,1).
\end{array}
$$
Both left tiles have their left side on the square boundary, so their horizontal choice is forced. The upper-right tile has a four-way crossing; the lower-right tile has north, east and west rays, and possibly a south ray. Its vertical choice is either forced or permitted. These choices yield a feasible type $S'$ of order $n$.

Apply the deletion operation four times.

1. Move the vertical base of the upper-right tile to the right, removing that tile and extending the upper-left tile across the top row.
2. Move the horizontal base of the widened upper-left tile upward. The upper row disappears, and both lower-row tiles extend to the top of the square.
3. Move the vertical base of the extended lower-right tile to the right. The lower-left tile now fills the entire top band.
4. Move the full-width horizontal base of this remaining band tile upward. It disappears, and all lower-strip rectangles that met the band extend to the top of the square.

These are precisely the base walls used by Lemma 4.1. In the first and third steps there is no intervening lower-left corner on the vertical wall. In the second step the separator between the lower-row tiles meets the horizontal wall from below at its upper endpoint. In the last step any vertical walls of lower-strip rectangles likewise meet the horizontal wall from below. No lower-strip rectangle has a lower-left corner on that wall, so the selected base wall extends over its full width. The argument includes the case where a lower-strip vertical wall ends at $x=1/2$.

After the last deletion, the remaining dissection has exactly the type $S$. To see this, note that the deleted band has merely resulted in a vertical stretching of the original compressed dissection: if $y_*<h$ is the greatest ordinate below $h$ of a horizontal side in the compressed dissection (possibly zero), keep the coordinates at or below $y_*$ fixed and send $[y_*,h]$ linearly onto $[y_*,1]$. This is an increasing coordinate reparametrization. The rectangle incidences, corner directions, base segment incidences and orders along the segments are unchanged. Indeed, collinear selected rays meet at a lower-left corner. If a perpendicular selected initial segment meets a base ray away from the segment's own lower-left corner, its rectangle occupies one side of that initial segment, so the intersection is a terminal T-junction of the base ray. Thus the endpoints relevant to the base decomposition are determined by incidences and selected directions, rather than by metric lengths. Consequently the inherited direction choices and canonical labeling give the original type, just as under the initial affine compression.

Each deletion recovers a prefix, so the first $m-1$ entries of $S'$ recover $S$. The construction is therefore injective on the $M_m$ smaller feasible types. In every chosen larger type, $e_n=(0,1)$, and its prescribed equal-area realization has the four-cell band.

For a dissection $D$ in the image, let $k(D)$ be the number of chosen larger types realizing $D$. Changing the upper-right direction in any one of these types to $(1,0)$ gives a further feasible type of the same dissection, distinct from all the chosen types because all those have $e_n=(0,1)$. Hence $t(D)\ge k(D)+1$. Even if several of the chosen types realize the same $D$, one unchosen type suffices for this inequality. Summing in (3) gives
$$
 M_n-f(n)\ge\sum_D k(D)=M_m=M_{n-4}.
$$
This proves (2). By (1), $M_{n-4}/M_n\to 8^{-4}$, which gives the asserted limsup bound.

## Related Work

The enumeration of equal-area rectangular dissections originated in a question of Ihringer, whose exact count remains a different problem. The original paper [1] both counts feasible types and explains why four-way crossings can lead to multiple descriptions; its generic algebraically independent area equality is not disputed. Our argument uses the type-counting and deletion theorems to obtain an unavoidable uniform loss for equal areas.

Lagarias, Spencer and Vinson [2] study the dyadic subclass, where rectangle sides have dyadic interval projections. Sloane [3], Section 4, discusses initial terms of the geometric counting sequence, using a nonsquare outer rectangle with rotations and reflections counted separately (affine rescaling gives the same count $f(n)$). The modern rectangulation enumeration of Asinowski, Cardinal, Felsner and Fusy [4] instead counts weak and strong combinatorial equivalence classes without requiring prescribed areas. These are different enumeration problems. We do not determine the true asymptotic of $f(n)$ or the optimal deficit constant.

## AI Usage
OpenAI Dot developed the argument and prepared the note.

## AI Reviewers
A separate OpenAI Dot agent independently checked the original source, the mathematical proof, including the stronger type injection, and the related literature. No human or Lean verification is claimed.


## References

1. Endre Boros and Zoltán Füredi. *Rectangular Dissections of a Square*. European Journal of Combinatorics 9(3) (1988), 271–280. [DOI](https://doi.org/10.1016/S0195-6698(88)80018-0), [full text](https://users.renyi.hu/~furedi/PUBS3/furedi_071_boros_rectangle_dissections_1988.pdf).
2. Jeffrey C. Lagarias, Joel H. Spencer and Jade P. Vinson. *Counting Dyadic Equipartitions of the Unit Square*. Discrete Mathematics 257 (2002), 481–499. [DOI](https://doi.org/10.1016/S0012-365X(02)00508-3), [full text](https://websites.umich.edu/lagarias/doc/equipartitions.pdf).
3. N. J. A. Sloane. *Recent and Noteworthy Sequences in the OEIS*. Preprint, 2012. [Full text](https://neilsloane.com/doc/sampler2.pdf), [OEIS A189243](https://oeis.org/A189243).
4. Andrei Asinowski, Jean Cardinal, Stefan Felsner and Éric Fusy. *Combinatorics of Rectangulations: Old and New Bijections*. Combinatorial Theory 5(1) (2025), Article 14. [DOI](https://doi.org/10.5070/C65165025), [arXiv:2402.01483](https://arxiv.org/abs/2402.01483).
