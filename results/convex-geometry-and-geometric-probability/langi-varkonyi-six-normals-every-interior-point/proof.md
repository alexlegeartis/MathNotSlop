# Proof

# Question

Let $n_K(c)$ count the distinct boundary points of a smooth strictly
positively curved plane convex body $K$ whose normal lines contain $c$.
In their survey, Lángi and Várkonyi [@lv §3.5, p. 18] ask whether
$\min_{c\in\operatorname{int}K}n_K(c)>4$ is possible for a body with
$C^2$ boundary and strictly positive curvature.

::: theorem
There is a real-analytic strictly positively curved convex plane body
$K$ with $$n_K(c)\ge6 \qquad\text{for every }c\in\operatorname{int}K.$$
The property persists under sufficiently small uniform radial
perturbations among smooth convex bodies.
:::

# Polygonal construction

For $j=0,1,2$, put $u_j=(\cos(2\pi j/3),\sin(2\pi j/3))$, $b=3/5$,
$v_j=-bu_j$, and let $P$ be the convex hull of these six points. All six
are exposed in their radial directions: the radial support at $u_j$ is
$1$, and that at $v_j$ is $b>1/2$. The cyclic vertices alternate between
these two types. At $u_j$, in the orthonormal frame $(u_j,Ju_j)$, where
$J$ rotates by $\pi/2$, the incident edge vectors pointing into the
hexagon are $$q_\pm=(b/2-1,\ \pm\sqrt 3 b/2).$$ Their inner product is
$1-b-b^2/2=11/50>0$. Every $c\in P\setminus\{u_j\}$ has $c-u_j$ in the
cone spanned by these vectors, hence $(c-u_j)\cdot q_\pm>0$. For either
edge and sufficiently small $t>0$, $$|u_j+tq_\pm-c|^2-|u_j-c|^2
=-2t(c-u_j)\cdot q_\pm+t^2|q_\pm|^2<0.$$ Thus all three $u_j$ are strict
local maxima of squared distance on $\partial P$ whenever $c$ is
different from them. If $c=u_j$, use $v_j$ instead of $u_j$. Its
incident inward edge vectors are $u_{j\pm1}+bu_j$ (indices modulo
three), whose inner products with $c-v_j=(1+b)u_j$ equal
$(1+b)(b-1/2)>0$. The same distance argument gives a strict local
maximum at $v_j$. The other two maxima remain. Therefore every reference
point in the closed polygon has three distinct strict local maxima on
its boundary.

# Uniform witnesses and smoothing

Use the radial parametrization $\gamma$ of $\partial P$ about the
origin. For each $c\in P$, choose three separated closed angular arcs,
one around each of its selected local maxima. At each vertex its squared
distance from $c$ strictly exceeds that at the two arc endpoints. The
six strict comparisons hold throughout a neighborhood of $c$. Finitely
many such neighborhoods cover $P$ by compactness; shrink to a bounded
open neighborhood $U$ of $P$ if necessary. Their finitely many strict
comparisons have uniformly positive margins after taking smaller
neighborhoods. Thus for any curve $\widetilde\gamma$ sufficiently
uniformly close to $\gamma$, every $c\in U$ has three separated arcs
each with an interior sample of greater distance than both endpoints. If
$\widetilde\gamma$ is a regular smooth embedded closed curve, these arcs
contain three distinct interior local maxima. Between each pair of
successive chosen maxima there is a point of value less than each
endpoint maximum (use the adjacent arc endpoints), so a minimum is
attained in the interior of each intervening arc. These give six
distinct critical parameters, including when critical points are
degenerate. At any such critical parameter the boundary normal line
contains $c$.

For an explicit smoothing let $n(\theta)=(\cos\theta,\sin\theta)$ and
put
$$h_\epsilon(\theta)=\epsilon\log\sum_{w\in\{u_j,v_j\}} e^{w\cdot n(\theta)/\epsilon}.$$
Write $z_w=w\cdot n(\theta)$ and
$p_w=e^{z_w/\epsilon}/\sum_v e^{z_v/\epsilon}$. Since $z_w''=-z_w$,
$$h_\epsilon+h_\epsilon''=
-\epsilon\sum_w p_w\log p_w+\epsilon^{-1}\operatorname{Var}_p(z_w')>0.$$
The support parametrization $h_\epsilon n+h_\epsilon'Jn$ has derivative
$(h_\epsilon+h_\epsilon'')Jn$. It is the boundary of a real-analytic
strictly convex body $K_\epsilon$, with everywhere positive curvature;
for example the derivative of its projection in any fixed normal
direction changes sign precisely at the two opposing normals, giving the
stated support. The inequality
$$h_P\le h_\epsilon\le h_P+\epsilon\log 6$$ gives
$P\subseteq K_\epsilon\subseteq P+\epsilon(\log6)B_2$. Since $P$
contains a disk of radius $r_0>0$ about the origin, the latter body lies
inside $(1+\epsilon\log6/r_0)P$. The radial parametrizations converge
uniformly and $K_\epsilon\subset U$ for small enough $\epsilon$. The
previous witness argument applies to every point of $K_\epsilon$, hence
to every interior point. The positive margins also give the asserted
stability. This proves the theorem.

#### Scope and related work.

The maximum or average number of concurrent normals has been studied
extensively; the question here is about the minimum over the entire
interior. Grebennikov's almost-every-normal result discussed in the
survey concerns a reference point with at least six normals, rather than
every interior reference point. We answer the explicit existence
question, not the higher extremal question of the largest possible
minimum.

#### AI Usage.

OpenAI Dot constructed the polygonal seed and the analytic smoothing
proof.

#### AI Reviewers.

Independent mathematical and primary-source review checked the angular
witnesses, compactness and smoothing.
