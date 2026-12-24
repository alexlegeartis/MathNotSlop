# The question

A metric space $X$ is uniformly approachable (UA) if for every
continuous $f:X\to\mathbb R$, compact $K\subset X$, and arbitrary
$M\subset X$, there is a uniformly continuous $g:X\to\mathbb R$ with
$g|_K=f|_K$ and $g(M)\subset f(M)$. Berarducci and Dikranjan [@bd §14,
Question 4, p. 52] asked for a characterization of UA subsets of
$\mathbb R$. Dikranjan and Repovs repeat the question in [@dr §7.1(2)].

::: theorem
**Theorem 1**. *Let $X\subset\mathbb R$ have its usual metric and
$Y=\overline X$. Then $X$ is UA if and only if
$$\operatorname{int}_{\mathbb R}J\subset X
 \quad\text{for every connected component }J\text{ of }Y.$$*
:::

# Proof

For necessity, suppose $z\in\operatorname{int} J\setminus X$ for some
interval component of $Y$. Choose $a,b\in X\cap J$ with $a<z<b$ (density
within the interior interval gives such points). The function
$f(x)=\mathbf 1_{x>z}$ is continuous on $X$. A UA approximation with
$K=\{a,b\}$ and $M=X$ would be uniformly continuous, take only values
zero and one, and agree with $f$ at both endpoints. It extends
continuously to $Y$, remaining zero-one valued. This contradicts
connectedness of $J$.

For sufficiency suppose the stated condition holds, and fix $f,K,M$. If
$K$ is empty, a constant chosen from $f(M)$, or any constant if $M$ is
empty, works. Otherwise define a function $G$ on $Y$, equal to $f$ on
$K$.

Consider first a bounded component $(a,b)$ of $\mathbb R\setminus K$,
with $a,b\in K$. If $(a,b)\subset Y$, then $[a,b]\subset X$ by the
interval-interior condition, and we set $G=f$ there. Otherwise choose
$c\in(a,b)\setminus Y$. Treat the pieces to the left and right of $c$
separately.

On the left, if $[a,d]\subset Y$ for some $a<d<c$, shorten $d$ if
necessary so that $[a,d]\subset X$. If $m\in M\cap(a,d]$ exists, use $f$
on $[a,m]$ and the constant $f(m)$ on $[m,c)\cap Y$. Otherwise choose
$C$ from $f(M\cap(a,c))$ if this set is nonempty, and $C=f(a)$
otherwise. Interpolate linearly between $f(a)$ and $C$ on $[a,d]$,
followed by the constant $C$. The interpolation encounters no point of
$M$ except possibly $a$.

If no interval $[a,d]$ lies in $Y$, choose a strictly decreasing
sequence $c_0=c,c_1,c_2,\ldots$ of points outside $Y$ tending to $a$.
Each shell $(c_{j+1},c_j)\cap Y$ is clopen in the left piece away from
$a$. Set $G$ there equal to $f(m_j)$ for any $m_j$ in its intersection
with $M$, and to $f(a)$ if there is no such point. These constants tend
to $f(a)$ by continuity of $f$ at $a$, so this defines a continuous
function on the left piece including the anchor. Use the reflected
construction for the right piece, anchored at $b$.

In every bounded gap the values constructed lie in the convex hull of
the values of $f$ on $X\cap[a,b]$, and $G(x)\in f(M)$ whenever $x\in M$
there. For the unbounded gaps use the following modifications. On a
right ray anchored at $a$, if the whole ray lies in $Y$ then it lies in
$X$; choose a finite $t>a+1$, with $t\in M$ if $M$ meets that far tail,
use $f$ through $t$, and clamp to $f(t)$ afterwards. If the ray is not
contained in $Y$, choose a finite missing $c$ and apply the anchored
construction up to $c$, making $G$ constant beyond $c$ with a value from
$f(M)$ on that tail if it is nonempty, or $f(a)$ otherwise. Reflect for
the left ray. This completes the definition and ensures the tails are
constant.

Continuity at points off $K$ follows directly from construction. At
$k\in K$, any sequence approaching $k$ in distinct bounded gaps must
have those gaps' lengths tend to zero: disjoint intervals of a fixed
positive length intersecting a bounded neighborhood are finite in
number. Then every point in those gaps lies arbitrarily near $k$, and
every constructed value is between values of $f$ there. Continuity of
$f$ at $k$ proves continuity of $G$ along such a sequence; sequences in
a fixed adjacent gap are already covered by the anchored construction.
The unbounded gaps are only two in number. Thus $G$ is continuous on
$Y$.

A continuous function on a closed subset of the line that is constant on
each tail beyond some bounded interval is uniformly continuous: use
uniform continuity on a compact middle enlarged by a unit collar, and
constancy on pairs outside the same collar at distance less than one.
Hence $g=G|_X$ is uniformly continuous, equals $f$ on $K$, and satisfies
$g(M)\subset f(M)$. $\square$

# Scope

The condition is also equivalent to thinness for subsets of the real
line. Indeed, the uniform quasi-components of any $F\subset\mathbb R$
are the intersections with components of $\overline F$: uniformly
continuous zero-one valued separating maps extend to $\overline F$,
while gaps in $\overline F$ supply such separators. If $F$ is closed in
$X$ and the criterion holds, any interior point of an interval component
of $\overline F$ belongs to $X$ and thus to $F$. The resulting
intersections are connected. Conversely a missing interior point already
disconnects a uniform quasi-component for $F=X$. General implications
from UA to thinness were known; we make no claim about thin spaces
outside subsets of $\mathbb R$, or the general 2-UA question in [@dr].
