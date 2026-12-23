#### The question.

In his 31 December 2014 update, Nandakumar (Nandakumar 2014) asks whether pairwise incongruent rectangles of the same area and bounded perimeter can tile the plane. Frettlöh repeats the question as [final item (5), p. 7 of the 2016 preprint](https://arxiv.org/pdf/1603.09132v1#page=7) (Frettlöh 2018), with the area normalized to one. Tiles are closed rectangles with pairwise disjoint interiors; T-junctions are allowed. Without a uniform perimeter bound, Nandakumar already observed a spiral construction, and Majer later gave a recursive half-strip construction (Majer 2025). Frettlöh also uses differently stretched half-strips for triangles. The new step is a rectangular half-strip whose widths are all distinct and bounded away from both zero and infinity.



**Theorem 1**. *The Euclidean plane has a locally finite tiling by pairwise incongruent unit-area rectangles with a common aspect-ratio bound less than $3$.*



# The widths

Let $a\in[69/100,3/4]$, put $w_0=a$, and solve $$\label{eq:system}
 \frac1{w_i}+\frac1{w_{i-1}+w_i}+\frac1{w_i+w_{i+1}}=2
 \qquad(i\ge1).$$ Given $s,t>0$, replacing the two neighboring widths by $s,t$ determines a unique positive root $w=F(s,t)$, since the left side decreases from infinity to zero. Implicit differentiation yields $$|F_s|+|F_t|=
 \frac{(w+s)^{-2}+(w+t)^{-2}}{w^{-2}+(w+s)^{-2}+(w+t)^{-2}}<\frac23.$$ Since $F(1,1)=1$, updating $w_i$ simultaneously to $F(w_{i-1},w_{i+1})$ with $w_0=a$ fixed maps the closed box $[2/3,4/3]^{\mathbb N}$ into itself and is a $2/3$-contraction in the supremum norm. Thus there is a unique fixed point in this box, continuous in $a$ by the uniform contraction estimate.

Put $z_i=(-1)^{i+1}(w_i-1)$ and $b_i=1/[2(w_{i-1}+w_i)]$. Subtracting the constant-width solution gives the exact equation $$\label{eq:average}
 (w_i^{-1}+b_i+b_{i+1})z_i=b_i z_{i-1}+b_{i+1}z_{i+1}.$$ After division, the two positive coefficients on the right sum to at most $2/5$, since $w_i b_i,w_i b_{i+1}\le1/3$. With $z_0=1-a>0$, iteration from zero in <a href="#eq:average" data-reference-type="eqref" data-reference="eq:average">[eq:average]</a> yields the unique bounded solution, and positivity propagates from $z_0$. Taking $M_i=\sup_{j\ge i} z_j$ gives $M_i\le (2/5)\max\{z_{i-1},M_i\}$, so $0<z_i\le(2/5)z_{i-1}$. In particular $d_i=z_{i-1}-z_i$ strictly decreases: $d_i>z_i>d_{i+1}$.

It follows that the widths $w_i=1+(-1)^{i+1}z_i$ for $i\ge1$ are all distinct, and likewise $w_{i-1}+w_i=2+(-1)^i d_i$ are all distinct. The first family is in $(5/6,7/6)$ and the second is in $(5/3,7/3)$; $a\le3/4$ is in neither. Choose $a$ so that $$\label{eq:cap}
 a\left(2-\frac1{a+w_1(a)}\right)=1.$$ At $a=69/100$, $w_1\le 1+(2/5)(31/100)=281/250$ and the left side is at most $90666/90700<1$. At $a=3/4$, $w_1>1$ and the left side is greater than $15/14$. Continuity gives the claimed choice in the open interval.

# The tiling

Set $x_0=-a,\ x_1=0,\ x_{i+1}=x_i+w_i$ for $i\ge1$. On $[x_{i-1},x_{i+1}]$ put a rail rectangle of height $t_i=1/(w_{i-1}+w_i)$, flush with the bottom $y=0$ for odd $i$ and with the top $y=2$ for even $i$. Over the open interval $(x_i,x_{i+1})$, $i\ge1$, exactly rails $i,i+1$ are present, one at the bottom and one at the top. Their gap has height $2-t_i-t_{i+1}=1/w_i$ by <a href="#eq:system" data-reference-type="eqref" data-reference="eq:system">[eq:system]</a>, so filling it with a middle rectangle gives area one. Over $[x_0,x_1]$ only the first bottom rail is present, and the cap $[x_0,x_1]\times[t_1,2]$ has area one by <a href="#eq:cap" data-reference-type="eqref" data-reference="eq:cap">[eq:cap]</a>. This tiles the half-strip: the elementary intervals exhaust it since $w_i>5/6$, and the rectangles include their boundaries. All horizontal widths are distinct.

<figure>

<figcaption>The beginning of the half-strip, schematically. The shaded rails alternate between the lower and upper boundaries.</figcaption>
</figure>

The smallest horizontal width is $a$, and the largest is $B=2+d_2<2+z_1$ because $d_i$ decreases. From <a href="#eq:average" data-reference-type="eqref" data-reference="eq:average">[eq:average]</a> at $i=1$ and $z_2\le (2/5)z_1$, $$\frac{z_1}{z_0}\le \frac{w_1 b_1}{1+w_1 b_1+(3/5)w_1 b_2}<\frac{31}{146}.$$ In fact $w_1 b_1\le281/907<31/100$ by $w_1\le281/250$, $a\ge69/100$; and $w_1 b_2>1/4$ since $w_1>1>w_2$. Hence $$B<2+\frac{961}{14600}<\frac{207}{100}<3a.$$ For $s$ in the nonempty interval $(B/\sqrt3,a\sqrt3)$, the area-preserving stretch $(x,y)\mapsto(x/s,sy)$ gives widths in $(1/\sqrt3,\sqrt3)$. Heights are their reciprocals. Taking stretches in a nondegenerate closed subinterval gives a common aspect-ratio bound strictly below $3$.

Translate and stack the stretched half-strips in each halfplane bounded by $x=0$, reflecting those on the left. Their heights $2s$ stay bounded below, so stacks indexed by $\mathbb Z$ cover the two halfplanes. The uniform side bounds give local finiteness. Choose their stretch factors in a countable enumeration before stacking. Congruence within a copy, other than equal widths, would require $s^2=uv$ for two original widths $u,v$. Against a previously chosen horizontal width $v'$, the new width $u/s$ cannot equal $v'$ or $1/v'$. Each step thus excludes at most countably many values of $s$. Choosing outside that set removes all congruences, including rotations that swap the two sides.

#### Scope.

We do not decide Nandakumar’s separate suggestion about aspect ratios below $2$ (Nandakumar 2016).

# AI Usage

OpenAI Dot developed the staggered half-strip, the contraction and alternating-width argument, and the common aspect-ratio estimate. It checked the original formulations and drafted the note.

# AI Reviewers

An independent OpenAI reviewer checked the original scope, contraction and decay, cap inequalities, exact half-strip geometry, the aspect bound, and avoidance of congruence after stretching.





Frettlöh, Dirk. 2018. “Noncongruent Equidissections of the Plane.” In *Discrete Geometry and Symmetry*, edited by Marston Conder, Antoine Deza, and Asia Ivić Weiss, 234:171–80. Springer Proceedings in Mathematics & Statistics. Springer. <https://doi.org/10.1007/978-3-319-78434-2_9>.





Majer, Pietro. 2025. “Answer to Tiling the Plane with Mutually Non-Congruent Equal Area Rectangles.” <https://mathoverflow.net/questions/434341/tiling-the-plane-with-mutually-non-congruent-equal-area-rectangles>.





Nandakumar, R. 2014. “Filling the Plane with Non-Congruent Pieces.” <https://nandacumar.blogspot.com/2014/12/filling-plane-with-non-congruent-pieces.html>.





———. 2016. “Non-Congruent Tiling: An Ongoing Story.” <https://nandacumar.blogspot.com/2016/06/non-congruent-tiling-ongoing-story.html>.




