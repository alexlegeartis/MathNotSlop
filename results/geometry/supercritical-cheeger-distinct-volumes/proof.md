# Two optimal volumes in a supercritical Cheeger problem (2022)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 22 December 2026; revised 1 January 2027.

## Abstract

We construct a bounded planar Jordan domain with no necks at any radius up to its inradius and two global $p$-Cheeger minimizers with different areas for some $p>1$. This answers the question of Caroccia and Saracco (2022) about uniqueness of the optimizing volume. Their suggested thin rectangular arm gives two extreme prescribed-curvature minimizers and an affine lower bound for perimeter. Strict convexity excludes intermediate optimizing areas, and compactness forces coexistence at a transition exponent.

Caroccia and Saracco [2, §4.1] asked whether the optimal volume of the planar $p$-Cheeger problem is uniquely determined by $p>1$ in a no-neck domain. The question appears in their 2022 preprint (v1, p. 13) and the published paper; see also [v3, p. 14](https://arxiv.org/pdf/2207.02044v3#page=14). They suggested that a thin rectangular arm could produce an affine segment of the isoperimetric profile. Leonardi and Saracco's prescribed-curvature theory [3, Theorem 2.3 and Remark 4.9] supplies the extremal minimizers of the associated perimeter-minus-area functional. We realize the suggested geometry in a polygon and use the global optimum to turn the affine segment into coexistence.

All areas are planar Lebesgue areas and $P$ is the full Euclidean distributional perimeter, with competitors measurable, of finite perimeter and of strictly positive area. A $p$-Cheeger set attains the infimum of $P(E)/|E|^p$ among such subsets of the domain. The no-neck condition means that the centers of any two open disks of a common radius contained in the domain can be joined by a continuous path of centers of contained disks of that radius.

**Theorem 1**. *The domain

$$
\Omega=\operatorname{int}\bigl(([-2,0]\times[-2,2])
       \cup([0,2]\times[-1/4,1/4])\bigr)
$$

is a bounded Jordan domain with boundary of area zero and has no necks of any radius up to its inradius. For some $p>1$, it has two $p$-Cheeger sets of different areas.*

*Proof.* *Geometry of the domain.* Set $a=1/4$. Let $C_r$ be the set of centers of open disks of radius $r>0$ contained in $\Omega$. The complement of $\Omega$ is the union of the four exterior half-planes of the box $(-2,2)^2$ and the set $Q=\{(u,v):u\geq 0,\ |v|\geq a\}$. A nearest point of $Q$ to $(x,y)$ is

$$
(\max(0,x),\ \max(a,y))\quad\text{if }y\geq0,
 \qquad
 (\max(0,x),\ \min(-a,y))\quad\text{if }y<0.
$$

Indeed the two coordinate distances are minimized independently. Thus, putting $g(x)=\max(0,-x)$ and $j(y)=\max(0,a-|y|)$, we have the exact disk-center criterion

$$
(x,y)\in C_r
 \iff
 -2+r\leq x\leq 2-r,\quad
 -2+r\leq y\leq 2-r,\quad
 r^2\leq g(x)^2+j(y)^2.
 \tag{1}
$$

Equality is permitted because the disks are open. This also shows that $C_r$ is closed.

For a center $(x,y)$, replacing $y$ by $(1-t)y$, $0\leq t\leq1$, preserves (1): the vertical box constraints are relaxed and $j$ cannot decrease. On the horizontal axis the admissible $x$'s form an interval, since $g(x)$ is nonincreasing. The vertical paths followed by a horizontal segment give a path of centers between any two members of $C_r$. Consequently $\Omega$ has no necks at every positive radius (with the assertion vacuous when $C_r$ is empty).

The boundary is the simple polygon through the ordered vertices

$$
(-2,-2),\ (0,-2),\ (0,-a),\ (2,-a),\
 (2,a),\ (0,a),\ (0,2),\ (-2,2).
$$

Its eight segments meet only at consecutive endpoints; the coordinate description of $\Omega$ in (1)'s complement shows that its boundary is exactly these segments and its interior is connected. Equivalently, $\Omega$ is the union of the two overlapping open rectangles $(-2,0)\times(-2,2)$ and $(-2,2)\times(-a,a)$. Hence it is a bounded Jordan domain, by the simple polygon case of the Jordan curve theorem [5, Theorem 63.4]. Each segment has area zero, and the polygon has finite perimeter by the Gauss--Green formula [4, Section 9.3]. The left rectangle has area 8 and the arm on the right has area $4a=1$; the joining seam contributes no area. In particular,

$$
M:=|\Omega|=9.
 \tag{2}
$$

The disk of radius 1 centered at $(-1,0)$ satisfies (1). If $r>1$ and a radius-$r$ disk fits, then (1) implies $x<0$, since $j(y)\leq a<1$. Also $-x\leq 2-r$, so

$$
r^2\leq (2-r)^2+a^2,\qquad
 r\leq1+\frac{a^2}{4}.
$$

It follows that the inradius $R$ satisfies $1\leq R\leq 65/64$, whence $\pi R^2<4(65/64)^2<21/4$. The domain is not a disk: a contained disk has area at most $\pi(65/64)^2<21/4<9$.

### The critical erosion

To find two sets with the same supporting functional, choose the radius $a$, exactly the half-width of the arm. Formula (1) gives

$$
\begin{array}{c|c}
 -2+a\leq x\leq -a & |y|\leq 2-a\\
 -a<x<0 & |y|\leq a-\sqrt{a^2-x^2}\\
 0\leq x\leq 2-a & y=0 .
\end{array}
\tag{3}
$$

For $x\leq-a$, $g(x)\geq a$, so only the box bounds matter. For $-a<x<0$, the condition forces $j(y)>0$ and is equivalent to the middle square-root bound. For $x\geq0$, it forces $j(y)=a$ and hence $y=0$.

Write $D=\overline{\operatorname{int}C_a}$. We claim $D=C_a\cap\{x\leq0\}$. Closedness of $C_a$ and the last row of (3) give one inclusion. For the other, from any $(x,y)\in C_a$ with $x\leq0$, move a positive fraction $t<1$ of the way towards $(-1,0)$. The four box inequalities in (1) become strict, $j((1-t)y)\geq j(y)$, and the square inequality becomes strict: if $x\leq-1$, the new $g$ is at least 1; if $-1<x\leq0$, the new $g$ is strictly greater than the original. The resulting points lie in the interior of $C_a$ and approach $(x,y)$ as $t\downarrow0$. Thus

$$
C_a=D\cup([0,2-a]\times\{0\}),\quad
 D\cap([0,2-a]\times\{0\})=\{(0,0)\}.
 \tag{4}
$$

The interior of $C_a$ is nonempty, as can also be seen from (1) at $(-1,0)$.

Let $E_0$ be the union of the radius-$a$ disks centered in $D$, and $E_1$ the corresponding union centered in all of $C_a$. Both are open subsets of $\Omega$. Put $V_i=|E_i|$. The rectangle $[-2+a,-a]\times[-2+a,2-a]$ lies in $D$ and hence in $E_0$, so

$$
V_0\geq (2-2a)(4-2a)=21/4>\pi R^2.
$$

Every center in $D$ has first coordinate at most zero, so $E_0\subset\{x<a\}$. But the positive-area rectangle $[1/2,1]\times[-a/2,a/2]$ belongs to $E_1$, by the centers $(x,0)$ in (3), and misses $E_0$. Thus $V_1>V_0$. Finally the rectangle

$$
[-2+a/16,-2+a/8]\times[2-a/8,2-a/16]
$$

has positive area in $\Omega$ and is disjoint from $E_1$: each point of it differs in both coordinates by at least $7a/8$ from every center allowed by the box part of (1). Its distance to any such center is greater than $a$. We have obtained

$$
\pi R^2<V_0<V_1<M.
 \tag{5}
$$

### The two extremal prescribed-curvature minimizers

We now use the earlier prescribed-curvature theory to compare global optima. The existence of $p$-Cheeger sets for $p\geq1$ follows from [2, Proposition 3.1]. Let $h$ be the ordinary Cheeger constant, the minimum of $P(E)/|E|$. The unit disk gives $h\leq2$. The planar isoperimetric inequality [4, Chapter 14], $P(E)\geq2\sqrt{\pi}\sqrt{|E|}$, and $|E|\leq9$, give $h\geq 2\sqrt{\pi}/3>1$. In particular,

$$
1/R\leq h<\kappa:=1/a=4.
$$

There are no necks for $r$ in a neighborhood of $a$ and $a<R$. By [3, Proposition 2.2], the decomposition of $C_a$ has no handles (curves joining two portions of its closed interior). The smallest and largest prescribed-curvature minimizers are $D+B_a$ and $C_a+B_a$ by [3, Theorem 2.3(i)–(ii)], where addition means the union of the corresponding open disks. These are precisely $E_0,E_1$. Since $\kappa>h$, the competitor class in [3, (1.5)] is the unrestricted Borel class. The empty set cannot minimize because a 1-Cheeger set $H$ has $P(H)-\kappa|H|=(h-\kappa)|H|<0$. Thus $E_0,E_1$ are positive-area finite-perimeter global minimizers of $P(E)-\kappa|E|$. The comparison also holds for Lebesgue measurable competitors, since intersecting a Borel representative with $\Omega$ changes neither area nor distributional perimeter. For their common minimum $b$,

$$
P(E_i)=\kappa V_i+b\quad(i=0,1),\qquad
 P(E)\geq\kappa|E|+b \quad\text{for all competitors }E.
 \tag{6}
$$

This is the supporting affine line behind the linear stretch of the isoperimetric profile identified in [3, Remark 4.9]. Only (6) at the endpoints is needed in the rest of the argument.

### Switching optimal volumes

At $p=1$, every minimizer $H$ minimizes $P(E)-h|E|$. Comparing its energy against $E_0$, and conversely comparing the energy of $E_0$ at slope $\kappa$ against $H$, gives

$$
P(H)-h|H|\leq P(E_0)-hV_0,\qquad
 P(E_0)-\kappa V_0\leq P(H)-\kappa|H|.
$$

Adding yields $(\kappa-h)(|H|-V_0)\leq0$, so $|H|\leq V_0$. Equality would make $H$ itself a minimizer at slope $\kappa$, because the two comparisons force $P(H)=P(E_0)$. But at the volume $V_0\in(\pi R^2,M)$ there is a unique prescribed curvature for isoperimetric sets, by [3, Theorem 2.4], equivalently [2, Theorem 3.3(i)]. Both slopes satisfy the source lower bound $1/R$. At $h$ the prescribed-curvature volume cutoff in [3, (1.5)] is $\pi/h^2\leq\pi R^2<V_0$, and at $\kappa>h$ the class is unrestricted. Our global minimizers are therefore within those classes and are isoperimetric at their own common volume; the uniqueness would give $h=\kappa$, a contradiction. Hence all optimal areas at $p=1$ are strictly below $V_0$.

Next let $p>1$ and assume a $p$-Cheeger set $E$ had area $v\in(V_0,V_1)$. Set $q=P(E)/v^p>0$ (by the isoperimetric inequality). Optimality compared with the two sets in (6) says $qV_i^p\leq\kappa V_i+b$. Since $v$ is a strict convex combination of $V_0,V_1$, strict convexity of $v\mapsto qv^p$ gives

$$
P(E)=qv^p<\kappa v+b.
$$

This contradicts (6). Thus all optimal areas for $p>1$ lie in the two ranges $(0,V_0]$ and $[V_1,M]$.

Every minimizer has area strictly greater than $V_1$ for some sufficiently large exponent. Indeed choose an integer $k\geq1$ with

$$
(M/V_1)^k>P(\Omega)/(hM),
$$

which is possible by (5) and $h>0$. Put $p_1=k+1$. For any competitor of area $v\leq V_1$,

$$
\frac{P(E)}{v^{p_1}}\geq \frac{h}{v^k}
 \geq\frac{h}{V_1^k}>\frac{P(\Omega)}{M^{p_1}}.
$$

The domain itself is admissible, so such $E$ cannot be optimal at $p_1$.

Finally, define two subsets of the connected parameter interval $[1,p_1]$:

$$
\begin{aligned}
 L&=\{p:\text{some }p\text{-Cheeger set has area }\leq V_0\},\\
 U&=\{p:\text{some }p\text{-Cheeger set has area }\geq V_1\}.
\end{aligned}
$$

They are closed. To see this, for a convergent sequence $p_n$ in either branch choose one corresponding optimal area $v_n$ in its defining range. The compactness conclusion of [2, Theorem 2.5(2)] gives a subsequence of $v_n$ converging to an optimal area at the limiting exponent. The closed inequality defining the branch is preserved. The theorem applies because the domain is Jordan, its boundary has area zero, it has no necks at every radius, and it is not a ball. Existence and the gap result give $L\cup U=[1,p_1]$. By the strict endpoint comparisons, $1\in L\setminus U$ and $p_1\in U\setminus L$. Connectedness then forces $L\cap U\ne\varnothing$. Any exponent $p_*$ in the intersection lies strictly between 1 and $p_1$ and has two actual global minimizers with areas at most $V_0$ and at least $V_1$, respectively. By (5), they have different areas, as claimed. ◻

## Related work

Earlier nonuniqueness results for generalized Cheeger sets need not give this answer. In particular Pratelli and Saracco [6, Theorem 3.6(iii)] obtained nonunique translates of topped rectangles of fixed area for their exponent $\alpha\in(1,2)$, i.e. $p=1/\alpha\in(1/2,1)$ in the notation here. This is subcritical and does not exhibit different optimal areas.

Brasco [1, Example 3.5] ([accepted manuscript, pp. 14--15](https://cvgmt.sns.it/media/doc/paper/6511/cheeger_constants_final_rev.pdf#page=14)) considered a different supercritical phenomenon (his parameter is the reciprocal of our exponent): on a disconnected union of disks the generalized Cheeger constant can differ from a sharp Poincaré--Sobolev constant. That example is not a no-neck Jordan domain, and addresses another question. The construction above answers the specific supercritical question in [2].

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/6888996faec32e0a8afc240b49f1dcfb574c9e64/results/geometry/supercritical-cheeger-distinct-volumes/lean) verifies the construction, the exact geometric inequalities and the coexistence of distinct-area global minimizers against all Lebesgue-measurable positive-area finite-perimeter competitors. Eight established inputs remain explicit: the simple polygon case of the Jordan theorem [5, Theorem 63.4], polygon finite perimeter and disk area and perimeter [4, Sections 9.2–9.3], the full planar isoperimetric inequality [4, Chapter 14], existence and optimal-volume compactness [2, Proposition 3.1 and Theorem 2.5(2)], the extreme prescribed-curvature minimizers and uniqueness of the curvature at a fixed area [3, Proposition 2.2 and Theorems 2.3–2.4]. The exact erosion, no-neck paths, area gap and crossover are proved, not additional premises. Earlier Lean developments include the [full isoperimetric inequality](https://github.com/TauCetiProject/TauCeti/blob/768f87b168e94d31fff78d21993f3aae4a721dbf/TauCeti/Analysis/BoundedVariation/Isoperimetric/Basic.lean#L363) and [ball perimeter formula](https://github.com/TauCetiProject/TauCeti/blob/e9293ca26d8692fc879d77d602883b29ba1c2c8a/TauCeti/Analysis/BoundedVariation/Ball.lean#L250) in Tau Ceti's variation model, and the [ordinary Cheeger lower bound](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Geometry/Convex/InnerParallel/PlanarCheeger.lean#L1311) in PaperLib. These separate developments are not instantiated in the present coordinate model and do not establish the supercritical coexistence theorem. Thirteen modules were independently replayed and the six main axiom reports use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the explicit polygon, the global variational crossover argument and its Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established inputs and formal coverage, independently replaying thirteen modules. This is not human peer review.

## Revision history

The exact distance-to-complement erosion calculation replaces the earlier slice argument. We use the prescribed-curvature minimizers and closed optimal-volume branches directly, without any differentiability assumption on the isoperimetric profile. The conclusion is unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/cab6778f306ff4caef0ccefd4261fbafcc733bf3/results/geometry/supercritical-cheeger-distinct-volumes/note.pdf).

## References

[1] Lorenzo Brasco. Beyond Cheeger's constant. *Collectanea Mathematica*, 2026. [doi:10.1007/s13348-026-00529-8](https://doi.org/10.1007/s13348-026-00529-8) · [arXiv:2404.03941v1](https://arxiv.org/abs/2404.03941v1).

[2] Marco Caroccia and Giorgio Saracco. Isoperimetric sets and $p$-Cheeger sets are in bijection. *Journal of Geometric Analysis*, 33:129, 2023. [doi:10.1007/s12220-022-01157-x](https://doi.org/10.1007/s12220-022-01157-x) · [arXiv:2207.02044v3](https://arxiv.org/abs/2207.02044v3).

[3] Gian Paolo Leonardi and Giorgio Saracco. The isoperimetric problem in 2D domains without necks. *Calculus of Variations and Partial Differential Equations*, 61:56, 2022. [doi:10.1007/s00526-021-02153-9](https://doi.org/10.1007/s00526-021-02153-9) · [arXiv:2108.10762v2](https://arxiv.org/abs/2108.10762v2).

[4] Francesco Maggi. *Sets of Finite Perimeter and Geometric Variational Problems: An Introduction to Geometric Measure Theory*. Cambridge University Press, 2012. [doi:10.1017/CBO9781139108133](https://doi.org/10.1017/CBO9781139108133).

[5] James R. Munkres. *Topology*. Prentice Hall, second edition, 2000.

[6] Aldo Pratelli and Giorgio Saracco. On the generalized Cheeger problem and an application to 2D strips. *Revista Matemática Iberoamericana*, 33(1):219–237, 2017. [doi:10.4171/RMI/934](https://doi.org/10.4171/RMI/934) · [arXiv:1409.6998v5](https://arxiv.org/abs/1409.6998v5).
