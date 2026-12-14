# A One-Eighth Bound for Radó’s Covering Problem for Squares

**Alexey Kravatskiy · 14 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Every finite family of closed axis-parallel squares has a pairwise disjoint subfamily covering at least one eighth of the area of its union. This improves the bound $1/8.4797\ldots$ of Bereg, Dumitrescu and Jiang. The proof selects either a largest square or three of its neighbors. Instead of requiring all three side lengths to exceed a fixed threshold, we balance the combined shortfall of two of them against the position of the third. When no such triple exists, eight rectangles account for the missing area around the largest square.

## The selection problem

Tibor Radó [1] asked in 1928 what fraction of the area covered by finitely many squares with parallel sides can always be retained by a disjoint subfamily. In the notation of Dall'Ara and Dumitrescu [3], the sharp fraction is $F(Q^2)$: translations and changes of scale are allowed. The congruent case $f(Q^2)$ is different.

**Theorem 1.** Let $\mathcal C$ be a finite family of closed axis-parallel squares of positive side length. There is a pairwise disjoint subfamily $\mathcal I$ such that

$$
  \sum_{Q\in\mathcal I}|Q|\ \ge\ \frac18\left|\bigcup_{Q\in\mathcal C}Q\right|,
$$

where $|\cdot|$ denotes area. Even boundary contact is forbidden between selected squares.

Bereg, Dumitrescu and Jiang [2, Theorems 4 and 5] proved $1/8.4797\ldots\le F(Q^2)\le 1/4-1/384$, where the decimal denotes the beginning of their denominator. Theorem 1 answers the square part of [3, §7.2(3)] affirmatively. The sharp constant remains open.

We follow the selection strategy of [2]. At each step, select one or three disjoint squares and delete every square meeting any selected square, including the selected squares themselves. We will show that the union of the deleted squares has area at most eight times the selected area. Summing over steps proves the theorem: the deleted unions cover the original union, and selections from distinct steps are disjoint.

Normalize one largest square to $S=[1,2]^2$. Call all squares meeting $S$, including $S$ itself, its neighbors. Their union $U$ lies in $[0,3]^2$. If $|U|\le8$, we can select $S$. Otherwise we must find three suitable neighbors.

## When three neighbors suffice

Fix the rational parameters

$$
 q=\frac{293}{1000},\qquad \rho=\frac98.
$$

**Lemma 2.** Suppose three pairwise disjoint neighbors have side lengths at least $1-a$, $1-c$, $1-d$, respectively, with $a,c,d\ge0$ and $a+c+\rho d\le q$. Selecting the three squares deletes a union of area at most eight times their total area.

*Proof.* Let the three squares be $Q_i$, their side lengths $u_i$, and $M=\sum_i u_i^2$. Since no square has side greater than one, every deleted square lies in some $T_i=Q_i+[-1,1]^2$. Each $T_i$ contains $S$.

To bound the union of the $T_i$, we may move the $Q_i$ independently, requiring only that they still meet $S$. These moves need not preserve disjointness: they are used only to obtain an upper bound. The left coordinate of $Q_i$ belongs to $[1-u_i,2]$. The area of the union of the $T_i$ is convex in this coordinate. Indeed, on each horizontal line the nonempty sections are intervals containing $[1,2]$, so their union has length equal to the largest right endpoint minus the smallest left endpoint. The set of nonempty sections does not change during a horizontal move. Integrating proves convexity. Thus we can move the coordinate to an endpoint without decreasing the area. Repeating in both directions puts each $Q_i$ at an exterior corner of $S$. If two occupy the same corner, their expansions are nested, so we may move the smaller to a vacant corner without loss.

Renumber so that the corner of $Q_1$ is adjacent to both others. The two adjacent intersections have areas $2+\min(u_1,u_i)$ for $i=2,3$. The diagonal and triple intersections are both $S$. Consequently the original deleted area is at most

$$
 M+8+4\sum_i u_i-\min(u_1,u_2)-\min(u_1,u_3)
 \ \le\ M+8+4\sum_i u_i-2\min_i u_i.
$$

It suffices to show that $7M-8-4\sum_i u_i+2\min_i u_i\ge0$. This expression is increasing in each $u_i$ on $[1-q,1]$. Substituting the three lower bounds, in any order, gives

$$
  3-10(s+d)-2\max(a,c,d)+7(a^2+c^2+d^2),\qquad s=a+c.
$$

If $\max(a,c,d)=\max(a,c)$, write $a,c=s/2\pm w$ with $w\ge0$, in either order, and use $14w^2-2w\ge-1/14$. If the maximum is $d$, use $a^2+c^2\ge s^2/2$. The respective lower bounds are

$$
 \begin{aligned}
 P_1(s,d)&=3-\frac1{14}-11s-10d+\frac72s^2+7d^2,\\
 P_2(s,d)&=3-10s-12d+\frac72s^2+7d^2.
 \end{aligned}
$$

Both decrease in $s$ on $[0,q]$, so substitute $s=q-\rho d$. The resulting quadratics in $d$ have leading coefficient $1463/128$ and respective minima on the real line

$$
 \frac{135851}{22859375},\qquad \frac{3794976}{22859375}.
$$

Both are positive, as required. ∎

## The eight missing rectangles

*Proof of Theorem 1.* Assume $|U|>8$ and suppose no triple satisfies Lemma 2. Let $l,r,b,t$ be the gaps from $U$ to the left, right, bottom and top sides of $[0,3]^2$, respectively. All four extrema are attained. Set $X=l+r$ and $Y=b+t$. The bounding rectangle has area $(3-X)(3-Y)>8$, so $0\le X,Y<1/3$.

Consider points of $U$ with $y<1-t$. If two such points have horizontal coordinates $a$ and $3-c$ with $a+c+\rho t\le q$, take neighbors containing these two points and a neighbor reaching $y=3-t$. They are pairwise disjoint: the first two points differ horizontally by at least $3-q>2$, and each differs vertically from the third by strictly more than two. Two intersecting squares of side at most one cannot contain such a pair of points. As each square meets $S$, their side lengths are at least $1-a,1-c,1-t$. This contradicts Lemma 2.

Translate the bounding rectangle to $[0,3-X]\times[0,3-Y]$. In these coordinates use the four strips

$$
  y<1-Y,\qquad y>2,\qquad x<1-X,\qquad x>2
$$

inside the rectangle. In the bottom strip, the preceding argument gives two empty rectangles, one against each vertical side, of height $1-Y$ and total width

$$
 E_b=(q-\rho t-X)_+,\qquad z_+=\max(z,0).
$$

Indeed, let $h_l,h_r$ be the infima of the distances of points of the translated $U$ in this strip to the left and right edges, setting both infima to $+\infty$ for an empty strip. We have $h_l+h_r\ge E_b$ by taking the two points independently. Use widths $\min(h_l,E_b)$ and $E_b-\min(h_l,E_b)$, respectively. Only interiors of the missing rectangles need be empty; this does not relax the strict separation in the selection argument.

By symmetry the top strip contributes two rectangles of height $1-Y$ and total width $E_t$. The left and right strips each contribute two of width $1-X$ and total heights $F_l,F_r$, where

$$
 E_t=(q-\rho b-X)_+,\qquad F_l=(q-\rho r-Y)_+,\qquad F_r=(q-\rho l-Y)_+.
$$

Write $E=E_b+E_t$ and $F=F_l+F_r$. Then

$$
 E\ge2q-2X-\rho Y,\qquad F\ge2q-2Y-\rho X.
$$

The area $D=9-|U|$ includes $3(X+Y)-XY$ outside the bounding rectangle. Inside it the two groups of rectangles contribute $(1-Y)E$ and $(1-X)F$, before subtracting their overlap.

Suppose first that $X,Y\le q$. Rectangles within the same group are disjoint up to their boundaries. Each bottom or top rectangle meets at most the left or right rectangle at the same corner: their short sides have length at most $q<1/3$, whereas the long sides have length greater than $2/3$. The overlap at a corner is the product of the two short sides. Its sum over all corners is at most $(q-Y)E$ and also at most $(q-X)F$. Subtracting the average of these two upper bounds gives

$$
\begin{aligned}
 D&\ge 3(X+Y)-XY+
 \left(1-\frac{q+Y}{2}\right)E+
 \left(1-\frac{q+X}{2}\right)F\\
 &\ge 4q-2q^2+\left[3-(2+\rho)(1-q/2)-q\right](X+Y)
       +XY+\frac{\rho}{2}(X^2+Y^2)\\
 &=\frac{500151}{500000}+\frac{637}{16000}(X+Y)
       +XY+\frac9{16}(X^2+Y^2)>1.
\end{aligned}
$$

If $X\ge q$, then $E=0$ and there is no overlap to subtract. Hence

$$
\begin{aligned}
 D&\ge 3(X+Y)-XY+(1-X)(2q-2Y-\rho X)\\
  &=2q+(3-\rho-2q)X+\rho X^2+(1+X)Y\\
  &\ge 2q+(3-\rho-2q)q+\rho q^2=\frac{8482057}{8000000}>1.
\end{aligned}
$$

The case $Y\ge q$ is symmetric. In all cases $D>1$, contradicting $|U|>8$. Thus an admissible triple exists whenever selecting $S$ is insufficient. The selection argument in the first section finishes the proof. ∎

## AI Usage
OpenAI Dot developed the argument, checked the rational inequalities and drafted the note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

1. T. Radó, [Sur un problème relatif à un théorème de Vitali](https://doi.org/10.4064/fm-11-1-228-229), Fundamenta Mathematicae **11** (1928), 228–229.
2. S. Bereg, A. Dumitrescu and M. Jiang, [On covering problems of Rado](https://adriandumitrescu.org/rado.pdf), Algorithmica **57** (2010), 538–561.
3. G. M. Dall'Ara and A. Dumitrescu, [Rado's covering problem for cubes and balls: a survey](https://arxiv.org/abs/2604.17509v3), arXiv:2604.17509v3 (2026), §7.2.
