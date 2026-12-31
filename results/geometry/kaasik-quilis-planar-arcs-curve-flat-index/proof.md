# Arbitrary countable curve-flat index on planar arcs (2026)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Every nonzero countable ordinal is the curve-flat index of a compact bounded-turning arc in the Euclidean plane, with $\sigma$-finite Hausdorff $1$-measure and Assouad dimension at most $7/4$. We obtain these arcs by transfinite gap filling and serial concatenation, with uniform local packing estimates. In particular, no compact metric space is universal for Lipschitz quotients onto compact spaces of finite Nagata dimension, doubling compact spaces, or compact spaces bi-Lipschitz embeddable in finite-dimensional Euclidean space. This answers Question 1 of Kaasik and Quilis, and also gives a negative answer to their Question 3 for every ambient dimension at least two.

## Original question

For a compact metric space $(X,d)$, a real-valued Lipschitz function $f$ is curve-flat if $\lambda(f(\gamma(K)))=0$ for every compact $K\subset\mathbb R$ and every Lipschitz map $\gamma:K\to X$, where $\lambda$ is Lebesgue measure. The successive curve-flat reductions of a compact metric space stabilize at a countable ordinal, its curve-flat index $\alpha_{\mathrm{cf}}(X)$ [Aliaga et al. (2022)](https://doi.org/10.1090/tran/8591); [Kaasik–Quilis (2026, v2)](https://arxiv.org/abs/2603.20177v2).

Kaasik and Quilis [Kaasik–Quilis (2026, v2)](https://arxiv.org/abs/2603.20177v2) ask whether a compact metric space can be universal for Lipschitz quotients onto each of three classes: compact spaces of finite Nagata dimension, doubling compact spaces, and compact spaces admitting a bi-Lipschitz embedding into a finite-dimensional Euclidean space. For each of these properties $P$, their Question 1 also asks:

> Do there exist compact metric spaces of arbitrarily high countable curve-flat index satisfying property $P$?

— [Kaasik and Quilis, Section 7, Question 1, p. 29](https://arxiv.org/pdf/2603.20177v2#page=29).

## Main result

**Theorem.** For every nonzero countable ordinal $\alpha$ there is a compact bounded-turning arc in $\mathbb R^2$ of curve-flat index $\alpha$, with $\sigma$-finite Hausdorff $1$-measure and Assouad dimension at most $7/4$. The arc can be chosen bi-Lipschitz equivalent to a $1$-bounded-turning arc of Nagata dimension at most $1$.

Consequently, no compact metric space is universal for Lipschitz quotients onto any of the three classes in Question 1. In addition, for every $n\ge2$ the curve-flat indices of compact subsets of $\mathbb R^n$ have no countable upper bound, answering Question 3 in the negative in that range.

The construction replaces the gaps of a snowflaked Cantor set by arcs from earlier stages, and at limit ordinals concatenates countably many such arcs. Three simultaneous packing bounds keep the Assouad dimension strictly below $2$, allowing a planar realization by the theorem of Herron and Meyer [Herron–Meyer (2012)](https://doi.org/10.4171/RMI/687).

## Reduction and ordered arcs

By Definition 5.21 and Proposition 5.22 of Aliaga, Gartland, Petitjean and Procházka [Aliaga et al. (2022)](https://doi.org/10.1090/tran/8591), the first reduction pseudometric is
$$
u_d(x,y)=\sup\bigl\{|f(x)-f(y)|:\ f:X\to\mathbb R
\text{ is curve-flat and }1\text{-Lipschitz}\bigr\}.
$$
The reduction is the metric quotient by its zero distances. Every $1$-Lipschitz scalar on the quotient pulls back to a curve-flat function. If $X$ is purely $1$-unrectifiable, this quotient is isometric to $X$; conversely equality with the original metric implies pure $1$-unrectifiability (Propositions 5.5 and 5.22–5.23 of [Aliaga et al. (2022)](https://doi.org/10.1090/tran/8591)). An ordinary compact interval reduces to a point, since a continuous curve-flat scalar on it has connected image of Lebesgue measure zero.

Write $d^0=d$ and $d^\xi$ for the stage-$\xi$ pseudometric on the original underlying set. At a successor, reduce the preceding metric quotient and pull back the resulting metric; at a limit $\lambda$, put $d^\lambda=\inf_{\xi<\lambda}d^\xi$. These pseudometrics decrease. Their metric quotients are compact, since the maps from $X$ are $1$-Lipschitz. The index is the least $\xi$ for which $d^{\xi+1}=d^\xi$. If a space eventually reduces to a point, but two designated original points are at positive distance at every earlier stage, its index is exactly that first collapse time: stabilization forces all subsequent stages to agree.

We will use the stronger form of bi-Lipschitz invariance
$$
c d\le e\le C d\quad\Longrightarrow\quad
c d^\xi\le e^\xi\le C d^\xi
\tag{1}
$$
for all ordinals $\xi$ and constants $0<c\le C<\infty$. At stage zero this is the hypothesis. If it holds at a stage, the two metric quotients have the same underlying classes, and the same Lipschitz-fragment tests. Their curve-flat scalar functions coincide, with Lipschitz constants compared by $c,C$. Rescaling the functions in the supremum proves (1) at the next stage. Limits follow by taking infima. A bi-Lipschitz map therefore preserves exact collapse time and index, as well as $\sigma$-finiteness of $\mathcal H^1$ and the Assouad and Nagata dimensions.

An ordered arc is $1$-bounded-turning if every subarc $[x,y]$ has diameter equal to $d(x,y)$. We construct, for each positive countable $\alpha$, a compact $1$-bounded-turning arc $A_\alpha$ with endpoint distance and diameter $1$, $\sigma$-finite $\mathcal H^1$, and the following property: its stage-$\alpha$ quotient is a point, but its original endpoints are at positive distance at every $\beta<\alpha$. The construction will also satisfy uniform packing bounds established below. The base is the usual interval $A_1=[0,1]$.

## The Cantor skeleton

Let $C$ be the middle-thirds Cantor set in $[0,1]$, let $s=\log 2/\log 3$, and equip $C$ with $d_C(x,y)=|x-y|^s$. The $2^m$ retained level-$m$ closed cylinders have $d_C$-diameter $2^{-m}$, so $\mathcal H^1(C,d_C)<\infty$. The complementary gaps at generation $m\ge1$ have endpoint separation $\ell_m=2^{-m}$ in $d_C$, and there are $2^{m-1}$ of them.

The skeleton is purely $1$-unrectifiable. Indeed, by the bi-Lipschitz embedding criterion of [Aliaga et al. (2022), Corollary 1.12](https://doi.org/10.1090/tran/8591), it suffices to rule out a bi-Lipschitz map from a compact set $B\subset\mathbb R$ of positive Lebesgue measure into $(C,d_C)$. Suppose such a map $\gamma$ exists, with upper Lipschitz constant $L$. Choose a density point $x$ of $B$ and distinct $y\in B$ tending to $x$. Put $\delta=\lambda([x,y]\setminus B)$, using the interval between $x$ and $y$. Then $\delta=o(|x-y|)$. For any $\epsilon>0$, divide that interval into mesh intervals of length $\delta+\epsilon$. Every complete mesh interval meets $B$, and by selecting a point from each and including the endpoints we obtain a monotone chain $t_0=x,\ldots,t_k=y$ in $B$ with maximum step $h\le2(\delta+\epsilon)$. Choose $\epsilon=o(|x-y|)$. The Euclidean triangle inequality followed by the upper Lipschitz bound gives
$$
\begin{aligned}
d_C(\gamma(x),\gamma(y))
&\le L\left(\sum_i |t_{i+1}-t_i|^{1/s}\right)^s\\
&\le Lh^{1-s}|x-y|^s=o(|x-y|).
\end{aligned}
$$
This contradicts the lower Lipschitz bound. The same argument applies to a subset of a real snowflake with exponent strictly between $0$ and $1$.

Let $F:C\to[0,1]$ be the Cantor function, reading ternary digits $0,2$ as binary digits $0,1$. It is monotone, continuous, surjective, and constant at the two endpoints of every complementary gap. It is $1$-Lipschitz for $d_C$. To verify the last assertion, within either first-level cylinder both distances scale by $1/2$. Across the cylinders, write $x=a/3$, $y=(2+b)/3$ with $a,b\in C$. We need
$$
1+F(b)-F(a)\le(2+b-a)^s.
$$
For $b\le a$ it follows by monotonicity and $2+b-a\ge1$. For $b>a$, the inductive bound gives the left side at most $1+t^s$ with $t=b-a\in[0,1]$. The function $t^s-(2+t)^s$ is increasing and equals $-1$ at $t=1$, so $1+t^s\le(2+t)^s$. This proves the inequality inductively on finite Cantor digit strings and then on $C$ by continuity.

Let $\rho$ be the finite-chain pseudometric on $C$ that permits an edge of cost $d_C(x,y)$ between any two points and a zero-cost edge across every gap. Then
$$
\rho(x,y)=|F(x)-F(y)|.
\tag{2}
$$
The right side is a lower bound for each chain cost by the properties of $F$. For $x\le y$, traverse the ordered level-$m$ cylinders from $x$ to $y$, paying at most $2^{-m}$ within each cylinder and crossing intermediate gaps for zero cost. Each cylinder maps onto a dyadic interval of length $2^{-m}$. At most $2^m(F(y)-F(x))+3$ cylinders are visited (including possible endpoint coincidences). The chain cost is at most $F(y)-F(x)+3\cdot2^{-m}$. Let $m\to\infty$ to prove (2). The quotient is therefore the ordinary interval. This is the first quotient of the rank-two example studied in Remark 6.9 of Flores et al. [Flores et al. (2025)](https://doi.org/10.1093/imrn/rnaf132).

## Successor ordinals

Suppose $A_\alpha$ has been constructed. For each complementary gap $I=(a,b)$ of $C$, let $\ell=d_C(a,b)$ and attach a copy $K_I=\ell A_\alpha$, identifying its two endpoints with $a,b$. Keep other points distinct. Equip the resulting ordered set $M$ with the largest gluing metric: the distance is the infimum of finite-chain costs permitting edges within the skeleton and within each attached copy, with their prescribed intrinsic metrics. The order is obtained by replacing each real gap by an ordered arc.

To calculate the reduction, use this fixed original set of points. For $\beta\le\alpha$, let $D_\beta$ be the same finite-chain pseudometric, with skeleton edges costing $d_C$ and copy edges costing $\ell d_{A_\alpha}^\beta$. Set
$$
r_\beta=d_{A_\alpha}^\beta(0,1),
$$
where $0,1$ are the original endpoints of $A_\alpha$. Then $0<r_\beta\le1$ for $\beta<\alpha$, and $r_\alpha=0$.

For $\beta<\alpha$, a chain between skeleton points consists, after deleting returning excursions and consolidating the others, of skeleton edges and complete gap crossings. A gap crossing costs at least $r_\beta\ell$ by the triangle inequality in its copy. Such crossings are available at that cost. Consequently
$$
r_\beta d_C(x,y)\le D_\beta(x,y)\le d_C(x,y)
\quad(x,y\in C).
\tag{3}
$$
For the two endpoints of a gap $I$, equality holds in the lower bound. Each copy's stage-$\beta$ quotient embeds isometrically into the full $D_\beta$ quotient: an outside detour through its two endpoints costs at least their intrinsic distance by (3), so it can be replaced by an intrinsic edge; a detour returning to the same endpoint can be erased. This argument also applies if some original internal points are identified with endpoints at stage $\beta$. The skeleton with metric $D_\beta$ is purely $1$-unrectifiable, by (3).

In particular, at $\beta=0$ the gluing preserves all component metrics and is a genuine metric $d=D_0$. An internal point has positive distance to each of its copy's endpoints, so separated components cannot have distinct points at distance zero. Choose homeomorphisms from the closures of the real gaps to the attached arcs and use the identity on the skeleton. The resulting bijection from $[0,1]$ to $M$ is continuous: inside a gap closure or the skeleton this follows from component isometry, and along a sequence passing through infinitely many distinct gaps tending to a skeleton point it follows because their diameters tend to zero and their endpoints tend to that point. More explicitly, every subsequence of a converging sequence has a further subsequence of one of these three kinds. Compactness of $[0,1]$ gives a homeomorphism. The space $M$ is compact and has $\sigma$-finite $\mathcal H^1$ by the countable union of its attached copies and the finite-measure skeleton.

We claim
$$
d_M^\beta=D_\beta\qquad (0\le\beta\le\alpha).
\tag{4}
$$
The initial case is the definition. Suppose it holds for $\beta<\alpha$. By isometric inclusion of each copy's stage-$\beta$ quotient, a curve-flat $1$-Lipschitz scalar on the whole preceding quotient restricts to one on the copy. Thus the reduction distances on each copy are bounded above by those in its own intrinsic next reduction. On the skeleton they are bounded above by $D_\beta\le d_C$. Taking finite chains gives $d_M^{\beta+1}\le D_{\beta+1}$.

Conversely, the natural map from the stage-$\beta$ quotient to the $D_{\beta+1}$ quotient is $1$-Lipschitz since the chain costs decrease. The pullback of a real $1$-Lipschitz function on its target is curve-flat on the skeleton, which is purely $1$-unrectifiable. On each copy it factors through the next intrinsic reduction, with a factor of Lipschitz constant at most one, so it is curve-flat there too. The stage-$\beta$ skeleton and copies are compact and countably cover the stage. For a Lipschitz fragment from a compact subset of $\mathbb R$ into that stage, the preimages of these compact pieces form a countable compact cover of its domain. On each preimage the scalar image has measure zero, and countable subadditivity gives measure zero on the whole fragment. Thus the pullback is curve-flat. Taking the supremum over target scalars (a distance-to-a-point function attains every pairwise distance) gives $D_{\beta+1}\le d_M^{\beta+1}$. This includes the case $\beta+1=\alpha$.

At a limit $\lambda\le\alpha$, the infimum over $\beta<\lambda$ commutes with the infimum over all finite chains on the fixed set. For each fixed finite chain the edge costs decrease to the stage-$\lambda$ costs; the infimum of the finite sum equals the sum of the infima because a common ordinal sufficiently far along the directed family works for all finitely many edges. This proves (4) at the limit.

At stage $\alpha$ all attached copies collapse. Equation (2) identifies the resulting skeleton quotient isometrically with $[0,1]$. The original extreme endpoints have distance one at this stage and hence positive distance before it. The next reduction of the interval is a point. The index of $M$ is exactly $\alpha+1$.

### Normalization by the diameter metric

Following the diameter-metric construction (Herron–Meyer [Herron–Meyer (2012)](https://doi.org/10.4171/RMI/687), Section 2.D, Lemma 2.2), define
$$
\widehat d(x,y)=\operatorname{diam}_d[x,y].
$$
It is a metric, since the subarc joining two points is contained in the union of the subarcs joining each to a third point, and the latter two subarcs intersect. Ordered subarc diameters in $\widehat d$ equal the new endpoint distances. In our gluing,
$$
d\le\widehat d\le5d.
\tag{5}
$$
The lower bound is automatic. If a subarc lies in one closed copy, its intrinsic $1$-bounded-turning property gives equality. Otherwise let $b$ be $x$ if $x\in C$, or the right endpoint of the copy containing $x$; similarly let $c$ be $y$ if $y\in C$, or the left endpoint of its copy, where $x\le y$. Then $b\le c$. The gluing distance $d(x,y)$ is the infimum over the possible endpoint choices $u$ on the left and $v$ on the right of
$$
d(x,u)+d_C(u,v)+d(v,y).
$$
A skeleton point has just its singleton choice. The formula follows by consolidating chains on the isometric skeleton. Since $u\le b\le c\le v$, each of $d_C(u,b),d_C(c,v),d_C(b,c)$ is at most $d_C(u,v)$. The triangle inequality and the infimum formula give
$$
d(x,b),\ d_C(b,c),\ d(c,y)\ \le d(x,y).
$$
The two partial subarcs have diameters exactly $d(x,b)$ and $d(c,y)$. Every copy wholly contained in the middle subarc $[b,c]$ has diameter $\ell\le d_C(b,c)$. Any two middle points can be joined through their skeleton endpoints, all within $[b,c]$, at cost at most $3d_C(b,c)$. Adding these three subarc diameters proves (5).

The metric $\widehat d$ is unchanged on each closed copy. On the skeleton, $d_C\le\widehat d\le5d_C$. With $D=\widehat d(0,1)$ we have $1\le D\le5$. Set $A_{\alpha+1}=(M,\widehat d/D)$. This is a normalized $1$-bounded-turning arc, with its constituent copies scaled by exactly $\ell/D$. The bi-Lipschitz comparison (1) preserves the index, endpoint positivity, and $\sigma$-finite measure.

## Limit ordinals

Let $\lambda$ be a positive countable limit ordinal, and choose positive ordinals $\alpha_n<\lambda$ increasing cofinally. Take copies $K_n=w_n A_{\alpha_n}$, $w_n=2^{-n}$. Join them in serial order by identifying the right endpoint of $K_n$ with the left endpoint of $K_{n+1}$, and add an ultimate point $\infty$. Write $a_n,b_n$ for the left and right endpoints and $d_n$ for the copy metric. For $x\in K_i$, $y\in K_j$, $i<j$, define the distance by
$$
d_i(x,b_i)+\sum_{i<k<j} w_k+d_j(a_j,y).
\tag{6}
$$
Inside one copy use its intrinsic metric; for $x\in K_i$ the distance to $\infty$ is $d_i(x,b_i)+\sum_{k>i}w_k$. The formula is consistent at shared endpoints. It is the serial finite-chain gluing metric, completed at $\infty$: paths detouring through other copies cannot shorten distances by the triangle inequality and nonnegative intermediate weights. Each copy embeds isometrically. The tail after copy $i$ has diameter $\sum_{k>i}w_k=2^{-i}$. This proves compactness, and ordered homeomorphisms from consecutive real intervals and the final endpoint give the arc topology. The arc is $1$-bounded-turning: for a subarc crossing copies, its diameter is at most the sum of its partial and full copy diameters (and an infinite tail, if present), exactly the endpoint-distance formula. The reverse bound is automatic. The total endpoint distance is one, and $\mathcal H^1$ is $\sigma$-finite.

At each stage $\beta$, replace the copy metrics by $w_n d_{A_{\alpha_n}}^\beta$ and the intermediate weights in (6) by $w_n r_n(\beta)$, where $r_n(\beta)$ is the stage-$\beta$ distance between the endpoints of $A_{\alpha_n}$. This gives exactly the reduction pseudometrics of the serial arc. At a successor the copies embed isometrically in the preceding serial quotient. The natural map to the next serial quotient is $1$-Lipschitz; pullbacks of scalar Lipschitz functions factor on every copy through its own reduction, and are curve-flat on the singleton $\infty$. The same countable compact-cover argument used for (4) proves that the next serial distances are lower bounds for the actual reduction. The opposite bounds follow by restricting to each copy and applying the triangle inequality along the intervening copies; for $\infty$, approximate it by finite endpoints with uniformly vanishing tail diameter. At limit stages the decreasing infima commute with finite sums, and also with the sums in the tail formula, by their uniform tail bound $\sum_{k>N}w_k$.

The original extreme endpoints at stage $\beta$ thus have distance $\sum_n w_n r_n(\beta)$. If $\beta<\lambda$, choose $n$ with $\alpha_n>\beta$ to see that this sum is positive. At $\lambda$ all copy metrics are zero, so the entire arc reduces to a point. The serial arc is $A_\lambda$ and has index exactly $\lambda$.

## Uniform packing estimates

The construction so far gives $\sigma$-finite $1$-bounded-turning arcs of all positive countable indices. We now show that their Assouad dimension is uniformly bounded strictly below two. Put $p=7/4$. A set is $t$-separated if distinct points have distance at least $t$. We establish the following three bounds simultaneously by transfinite induction, with
$$
C_0=1000,\qquad C_1=22000,\qquad C_2=65000.
$$
For a normalized arc $A$, the bounds are:
- (G) Throughout $A$, at scale $0<t\le1$, at most $C_0t^{-p}$ separated points.
- (E) In an endpoint subarc of diameter $R>0$, at scale $0<t\le R$, at most $C_1(R/t)^p$.
- (L) In every subarc of diameter $R>0$, at scale $0<t\le R$, at most $C_2(R/t)^p$.
By endpoint subarc we mean a subarc from either original extreme endpoint. If $t>R$, or if the subarc is a singleton, there is at most one point. Scaling both the metric and the scales preserves these estimates. The interval $A_1$ satisfies all three bounds because $\lfloor R/t\rfloor+1\le2(R/t)^p$.

### Estimates on the skeleton

If $a\le b$ lie in $C$ and $d_C(a,b)\le R$, an $u$-separated skeleton subset of $[a,b]$ has at most $8R/u$ points when $0<u\le R$. For $R<1$, choose a coarse level $j$ with $2^{-j}\ge R>2^{-j-1}$; for $R\ge1$, use $j=0$. When $R\le1$, the real interval has span at most $3^{-j}$ and meets at most two level-$j$ cylinders, because their gaps are at least $3^{-j}$. For $u\le1$ choose a fine level $m$ with $2^{-m}<u\le2^{-(m-1)}$. If $m\ge j$, each such coarse cylinder has $2^{m-j}$ fine descendants, which have diameter less than $u$. The number of points is thus at most $2\cdot2^{m-j}\le8R/u$. If $m<j$, the whole span has diameter less than $u$, and there is at most one point. The same holds if $u>1$; if $u>R$ there is always at most one point.

Distinct generation-$m$ gaps have left endpoints separated in $d_C$ by at least their size $\ell=2^{-m}$. Hence the number of such gaps wholly enclosed between $a,b$ is at most $8R/\ell$, and all their sizes are at most $R$. Summing over the generations gives
$$
\sum_{I\subset[a,b]}\ell_I^p
\le \frac{8R^p}{1-2^{-(p-1)}}<20R^p .
\tag{7}
$$
On the entire skeleton the sharper exact sum is
$$
A_p=\sum_{m\ge1}2^{m-1}2^{-mp}
=\frac{1}{2(2^{p-1}-1)}<\frac34.
\tag{8}
$$
Both strict constants use $p=7/4$ and $2^{-3/4}<3/5$.

### Packing at a successor

First work in the unnormalized diameter metric $\widehat d$ of the successor construction. Every gap copy is intrinsically $\ell A_\alpha$ and the skeleton satisfies $d_C\le\widehat d\le5d_C$.

Let $a,b$ be skeleton points and $R\ge d_C(a,b)$, $0<t\le R$. Consider a $t$-separated set in their middle subarc. For large gap copies $\ell\ge t$, use (G) on each; by (7) the total is at most $20C_0(R/t)^p$. Medium copies, with $t/4\le\ell<t$, contain at most one selected point each. At most three dyadic sizes occur, with at most $8R/\ell\le32R/t$ gaps at each size: their total contribution is at most $96R/t$. For the remaining points (skeleton points and points in small gaps $\ell<t/4$), send a point of a copy to its left endpoint and keep a skeleton point fixed. Every displacement is less than $t/4$. The images are $\widehat d$-separated by at least $t/2$ and therefore $d_C$-separated by at least $t/10$. The skeleton bound gives at most $80R/t$ such points. Endpoints of copies are assigned to the skeleton. Thus the middle estimate is
$$
(20C_0+176)(R/t)^p.
\tag{9}
$$

For (G), apply the same estimates on the entire successor with the sharper global sum (8); the large-gap contribution is at most $C_0 A_p t^{-p}$. The medium and small/skeleton contributions are bounded by $96/t$ and $80/t$ using $R=1$ in the skeleton bounds (this remains valid for $t\le D\le5$: for $t>1$ there are no large gaps and $t/10\le1$). The normalized separation scale $r\le1$ gives $t=Dr\ge r$. The total is at most
$$
C_0 A_p t^{-p}+176/t
\le (3C_0/4+176)r^{-p}\le C_0r^{-p}.
$$
The global constant does not grow at a successor.

For (E), let the endpoint subarc have diameter $R$ in $\widehat d$ and scale $t\le R$. Its middle lies between skeleton endpoints and is covered by (9). The other endpoint may lie in a partially traversed gap of size $\ell$. In this case $\ell\le R$: for an arc from the initial endpoint to a point in $(a,b)$, the left endpoint of the gap satisfies $a\ge b-a$ (each generation-$m$ gap starts at or after $3^{-m}$). Thus $d_C(0,a)\ge\ell$ and the subarc contains this skeleton interval. From the other extreme the argument uses $1-b\ge b-a$. By (G), its partial copy contains at most $C_0(R/t)^p$ separated points, or one if $\ell<t$. Hence (E) follows from
$$
21C_0+176\le C_1.
$$

For (L), a subarc wholly contained in a single copy inherits its own bound. Otherwise split it into two possible partial end-copy subarcs and the middle between skeleton points. Each partial is an endpoint subarc in its own copy of diameter at most $R$, and contributes at most $C_1(R/t)^p$ (or one if its diameter is less than $t$). The middle is bounded by (9). Thus
$$
2C_1+20C_0+176\le C_2
$$
gives (L). The endpoint and general bounds pass unchanged to the normalized metric, because both scales are divided by $D$.

### Packing at a limit

The serial gluing uses weights $w_n=2^{-n}$ and requires no further normalization. Observe that a consecutive tail of complete pieces with $w_n<t$ contains at most two $t$-separated points: its first piece has diameter less than $t$, and the remaining tail (or finite consecutive remainder) has diameter at most $\sum_{k>n}w_k=w_n<t$. The estimate remains valid at the shared junctions and at $\infty$; overcounting a junction is harmless.

For (G), all pieces with $w_n\ge t$ contribute by their global inductive estimates; the small tail contributes at most two. Since
$$
\sum_n w_n^p=\frac{1}{2^p-1}<\frac12,
$$
their total is at most $(C_0/2+2)t^{-p}\le C_0t^{-p}$.

For (E) from the initial endpoint, a subarc contained in the first copy inherits its bound. Otherwise its diameter satisfies $R\ge w_1=1/2$, and the global estimate gives $C_0t^{-p}\le2^p C_0(R/t)^p\le C_1(R/t)^p$. For an endpoint subarc from a point of copy $i$ to $\infty$, $R\ge\sum_{j>i}w_j=w_i$ by (6). Include the whole copy $i$ and all subsequent pieces. The large ones contribute at most
$$
C_0t^{-p}\sum_{j\ge i}w_j^p
\le \frac{C_0}{1-2^{-p}}(R/t)^p
<2C_0(R/t)^p.
$$
The small tail contributes at most two. Thus (E) holds also at this endpoint; the singleton at $\infty$ is immediate.

Finally a general subarc entirely in a copy inherits (L). If an end of the whole arc belongs to it, (E) suffices. Otherwise take two partial copies and the intervening complete pieces, allowing singleton parts at junctions. The partial subarcs contribute at most $2C_1(R/t)^p$ by (E). The sum of diameters of the intervening complete pieces is at most $R$ by (6), so the sum of their $p$th powers is at most $R^p$, since $p\ge1$. The large complete pieces contribute at most $C_0(R/t)^p$, and the small complete pieces form a consecutive tail with at most two separated points. This gives
$$
2C_1+C_0+2\le C_2.
$$
The simultaneous induction proves (G), (E), and (L) for every positive countable ordinal.

## Geometric properties and planar realization

For finite Nagata dimension, use the definition in [Lang–Schlichenmaier (2005)](https://doi.org/10.1155/IMRN.2005.3625): at each scale $r>0$ cover by sets of diameter at most a fixed multiple of $r$, with every set of diameter at most $r$ meeting at most a bounded number of cover members. Starting at the initial endpoint of $A_\alpha$, create consecutive closed subarcs of diameter $2r$ until the remaining subarc has diameter at most $2r$, then retain the possibly shorter last subarc. The next point of distance $2r$ exists whenever the remaining diameter exceeds $2r$, by continuity; distance is monotone away from an endpoint in the arc order. The successive points are pairwise at least $2r$ apart, so compactness ensures termination. No subset of diameter at most $r$ can meet two nonadjacent cover subarcs: between the two selected points lies a complete intermediate subarc of diameter $2r$, whose endpoints are therefore at distance $2r$. By $1$-bounded turning, the two selected points are at distance at least $2r$, including shared endpoint cases. Thus the Nagata dimension is at most one, with cover diameter constant two.

For the Assouad bound, a closed metric ball of radius $R$ in a $1$-bounded-turning arc is a subarc, by monotonicity of distance to the center on either side. Its diameter is at most $2R$. A maximal $t$-separated subset, where $0<t<R$, is finite by (L), and its open $t$-balls cover the ball. There are at most $C_2(2R/t)^p$ centers by (L), with the singleton or $t$ above diameter cases immediate. This proves Assouad dimension at most $p=7/4$ and hence doubling.

To obtain a planar arc, take two isometric copies of a normalized arc $A$ and identify their corresponding endpoints $0,1$ in pairs. Give the resulting circle $\Gamma$ its finite-chain gluing metric. Each copy is isometric: every outside detour between the shared endpoints costs at least their distance one, and one returning to the same endpoint can be erased. Between $x,y$ in distinct copies the distance is exactly
$$
\min\{d_A(x,0)+d_A(0,y),\ d_A(x,1)+d_A(1,y)\},
\tag{10}
$$
where each point uses its own copy. A finite path must pass through a shared endpoint, and any extra crossing cannot improve this minimum by the triangle inequality. The upper bound is attained by choosing a shared endpoint. Compactness and the underlying circle topology follow from endpoint gluing of two compact arcs.

Two points in one copy have a joining subarc of diameter equal to their distance. For points in different copies choose the endpoint giving (10): the joining subarc through that endpoint has diameter at most the sum of the two partial subarc diameters, which equals this distance by $1$-bounded turning. It also has diameter at least the distance. Hence $\Gamma$ is a $1$-bounded-turning metric Jordan curve.

A ball in $\Gamma$ of radius $R$ intersects each copy in a subset of intrinsic diameter at most $2R$, since the copies are isometric. Such a subset lies in an ordered closed subarc of diameter at most $2R$: take the least and greatest points of its closure and use $1$-bounded turning. By (L), for $0<t<R$ a $t$-separated subset of each intersection has cardinal at most $C_2(2R/t)^p$, or one when its diameter is less than $t$. Thus $\Gamma$ has Assouad dimension at most $7/4$ and is doubling.

By the Tukia–Väisälä characterization, a bounded-turning doubling metric circle is a metric quasicircle (as recalled by Herron and Meyer [Herron–Meyer (2012)](https://doi.org/10.4171/RMI/687), p. 2). Their Theorem (C), p. 3 of the arXiv version, gives a bi-Lipschitz realization in the plane when the Assouad dimension is strictly less than two. Restrict it to one copy of $A_\alpha$. The image is a bounded-turning compact planar arc of exactly the same curve-flat index by (1), with $\sigma$-finite $\mathcal H^1$, Assouad dimension at most $7/4$, and finite Nagata dimension. This proves the theorem.

For each of the three properties in Question 1, our planar examples realize every positive countable index simultaneously. The singleton realizes index zero. If a compact space $U$ were universal for Lipschitz quotients onto compact spaces with any one of these properties, choose a planar example of index $\alpha_{\mathrm{cf}}(U)+1$, which is a countable ordinal. Theorem 4.3 of Kaasik and Quilis [Kaasik–Quilis (2026, v2)](https://arxiv.org/abs/2603.20177v2), p. 11, states that a Lipschitz quotient of a compact domain cannot increase the curve-flat index. Applied to the required quotient of $U$, it gives a contradiction. This uses Lipschitz quotients (surjective Lipschitz and co-Lipschitz maps), not arbitrary Lipschitz surjections. The same planar examples lie isometrically in $\mathbb R^n$ for every $n\ge2$, so Question 3 has a negative answer for each such $n$. The bound for $n=1$ is already known, as noted in [Kaasik–Quilis (2026, v2)](https://arxiv.org/abs/2603.20177v2), p. 30.

## Related Work

The transfinite reduction and its scalar characterization are due to Aliaga, Gartland, Petitjean and Procházka [Aliaga et al. (2022)](https://doi.org/10.1090/tran/8591). In particular, Example 5.25 suggests iterating the gap-filling construction to bounded-turning arcs of arbitrarily large countable index, with the $\sigma$-finite measure condition made explicit in the revised version. Flores et al. [Flores et al. (2025)](https://doi.org/10.1093/imrn/rnaf132), Remark 6.9, identify the interval quotient of the earlier gap-filled Cantor example and ask which compacta can arise as curve-flat quotients. These results supply the starting mechanism and the rank-two case.

Kaasik and Quilis [Kaasik–Quilis (2026, v1)](https://arxiv.org/abs/2603.20177v1); [Kaasik–Quilis (2026, v2)](https://arxiv.org/abs/2603.20177v2) prove the existence of compact metric spaces of arbitrary countable curve-flat index without the geometric restrictions, and a more general theorem giving compact targets as high-order quotients. Their construction with attached threads and pieces is not asserted to satisfy all the geometric restrictions of Question 1; the later version poses that question explicitly and discusses finite Nagata dimension for finite ordinals. Their Theorem 4.3 gives the index monotonicity used above. Our contribution is the constrained ordinal construction with exact endpoint collapse times and uniform local packing estimates of exponent below two. The diameter metric and planar uniformization are established tools from Herron and Meyer [Herron–Meyer (2012)](https://doi.org/10.4171/RMI/687), not new embedding theorems. This answers Question 1 together with the linked Question 3 consequence for $n\ge2$; it does not address their Question 2.

## AI Usage

OpenAI Dot developed the ordinal construction, the reduction identities, and the uniform three-part packing argument, and checked the relevant literature.

## AI Reviewers

A separate OpenAI Dot researcher checked the original question, the transfinite reduction and limit arguments, the packing estimates and their constants, the planar realization, and the relevant prior work.


## References

- R. J. Aliaga, C. Gartland, C. Petitjean and A. Procházka, *Purely 1-unrectifiable metric spaces and locally flat Lipschitz functions*. Transactions of the American Mathematical Society 375 (2022), 3529–3567. [doi:10.1090/tran/8591](https://doi.org/10.1090/tran/8591); [arXiv:2103.09370v1](https://arxiv.org/abs/2103.09370v1), [v2](https://arxiv.org/abs/2103.09370v2).
- G. Flores, M. Jung, G. Lancien, C. Petitjean, A. Procházka and A. Quilis, *On curve-flat Lipschitz functions and their linearizations*. International Mathematics Research Notices 2025 (11), rnaf132. [doi:10.1093/imrn/rnaf132](https://doi.org/10.1093/imrn/rnaf132); [arXiv:2411.08369](https://arxiv.org/abs/2411.08369).
- J. K. Kaasik and A. Quilis, *Curve-flat functions and Lipschitz quotients* (2026), [arXiv:2603.20177v1](https://arxiv.org/abs/2603.20177v1).
- J. K. Kaasik and A. Quilis, *Universality of Lipschitz quotients and the curve-flat index* (2026), [arXiv:2603.20177v2](https://arxiv.org/abs/2603.20177v2).
- D. A. Herron and D. Meyer, *Quasicircles and bounded turning circles modulo bi-Lipschitz maps*. Revista Matemática Iberoamericana 28 (2012), 603–630. [doi:10.4171/RMI/687](https://doi.org/10.4171/RMI/687); [arXiv:1006.2929v2](https://arxiv.org/abs/1006.2929v2).
- U. Lang and T. Schlichenmaier, *Nagata dimension, quasisymmetric embeddings, and Lipschitz extensions*. International Mathematics Research Notices 2005 (58), 3625–3655. [doi:10.1155/IMRN.2005.3625](https://doi.org/10.1155/IMRN.2005.3625).
