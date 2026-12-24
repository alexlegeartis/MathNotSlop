# Proof

# Question

Write $n(K,c)$ for the number of normals of $K$ passing through $c$.
Following Domokos and Lángi [@dl Definition 1],
define$$\bar n(K)=|K|^{-1}\int_K n(K,c)\,dc.$$ At a nonsmooth boundary
point a normal means a line perpendicular to a supporting line, starting
at that point. Their Question 1 [@dl §4, p. 11 of the preprint] asks
whether $\bar n(K)>8$ is possible. The issue is distinct from the
maximum normal count or the mean over the boundary.

::: theorem
The convex polygon with vertices in cyclic order
$$(0,6),(0,3),(1,1),(3,0),(6,3),(6,6)$$ has $\bar n(P)=458/57>8$. There
also exists a real-analytic strictly positively curved plane convex body
$K$ with $\bar n(K)>8$.
:::

# Exact polygon calculation

For a convex polygon with strictly turning vertices $v_i$, let
$d_i=v_{i+1}-v_i$ and $$S_i=\{c:0\le(c-v_i)\cdot d_i\le |d_i|^2\}.$$ For
almost every interior point $c$, the normals starting on the relative
interior of edge $i$ are exactly the unique strict distance minimum on
that edge when $c$ belongs to the interior of this strip. At a vertex
$v$, the vector $c-v$ is a positive combination of its inward-pointing
incident edge vectors $e,f$. This vertex is a normal point exactly when
$(c-v)\cdot e$ and $(c-v)\cdot f$ are both positive, outside the
exceptional perpendicular lines through vertices. The distance then
strictly decreases when moving away from the vertex on either edge, so
the vertex is a strict local maximum of squared distance. Both products
cannot be negative, since their appropriate positive combination is
$|c-v|^2$. All other vertices are locally monotone. Distinct maxima and
minima alternate around the boundary, since the distance function is
piecewise quadratic with a finite set of strict extrema. Hence
$$n(P,c)=2\sum_i\mathbf1_{S_i}(c),\qquad
\bar n(P)=\frac{2}{|P|}\sum_i|P\cap S_i|.$$ This is also consistent with
Hann's face-wedge formulas reported in the original survey.

The displayed polygon is convex: the oriented edges each leave every
other vertex strictly to their left. Its area is $57/2$. Clipping by
both halfplanes of each perpendicular strip and applying the shoelace
formula gives the exact table, in cyclic edge order:
$$\begin{array}{c|rrrrrr}
 i&0&1&2&3&4&5\\\hline
 |P\cap S_i|&18&55/4&55/4&45/2&18&57/2
\end{array}$$ The calculation is elementary: for a halfplane $F(x)\ge0$
with affine $F$, an edge with opposite-sign endpoint values at $a,b$ is
clipped at $a+[F(a)/(F(a)-F(b))](b-a)$, then the surviving cyclic
vertices are used in the area formula. The companion `check.py` replays
the complete calculation with rational arithmetic. The sum of the six
areas is $229/2$, proving
$$\bar n(P)=\frac{2(229/2)}{57/2}=\frac{458}{57}=8+\frac{2}{57}.$$

# Smooth approximation

Translate $P$ so the origin lies in its interior. With
$n(\theta)=(\cos\theta,\sin\theta)$ and $z_i=v_i\cdot n(\theta)$, set
$$h_\epsilon(\theta)=\epsilon\log\sum_i e^{z_i(\theta)/\epsilon}.$$ Then
$h_P\le h_\epsilon\le h_P+\epsilon\log 6$; differentiating twice gives
$h_\epsilon+h_\epsilon''=\epsilon H(p)+\epsilon^{-1}\operatorname{Var}_p(z_i')>0$,
where $p_i$ are the positive exponential weights and $H$ their entropy.
Thus $h_\epsilon$ is the support function of a real-analytic positively
curved convex body $K_\epsilon$. As $\epsilon\downarrow0$,
$P\subseteq K_\epsilon$ and the radial parametrizations converge
uniformly, since $P$ contains a fixed positive-radius disk and
$K_\epsilon\subset P+\epsilon(\log6)B_2$.

For each fixed generic interior point $c\in P$, all its finitely many
strict local distance extrema admit separated closed angular arcs with
strict comparisons against both endpoints. Uniform convergence of the
radial distance functions preserves these comparisons for sufficiently
small $\epsilon$ depending on $c$. Every preserved extremum yields a
distinct normal of $K_\epsilon$ through $c$. Therefore
$\liminf_{\epsilon\downarrow0} n(K_\epsilon,c)\ge n(P,c)$ almost
everywhere on $P$. The normal count is measurable: at least $k$
different stationary normal parameters can be expressed as a countable
union over a positive lower angular separation bound of closed
projections of compact tuples of boundary parameters. Fatou's lemma and
area convergence give $$\liminf_{\epsilon\downarrow0}\bar n(K_\epsilon)
\ge \bar n(P)>8.$$ This proves the stronger smooth existence statement.

# A product consequence in all higher dimensions

For convex bodies $P,Q$ and interior reference points $(c,d)$, the
product normal cone identity gives
$$n(P\times Q,(c,d))+1=(n(P,c)+1)(n(Q,d)+1).$$ Indeed a factor boundary
point must be a normal point for its reference, or the factor coordinate
must equal the interior reference point (zero normal component). All
combinations except the pair of interior reference points lie on the
product boundary and are normal points. These statements use the normal
line through a specified boundary point, so each such pair is counted
exactly once. By Fubini,
$\bar n(P\times Q)+1=(\bar n(P)+1)(\bar n(Q)+1)$. An interval has two
normal endpoints through every interior point. Hence for $m\ge2$ the
polygon above times an $(m-2)$-dimensional box satisfies
$$\bar n(P\times[-1,1]^{m-2})+1=\frac{515}{57}3^{m-2}>3^m.$$ Thus the
broader existence question mentioned in the introduction of the source,
with threshold $3^m-1$, also has a positive answer in every dimension.
This product argument is not a higher-dimensional smoothness assertion.

#### Scope and prior.

The classical upper bound $12$ and the centrally symmetric bound $8$ are
described by Domokos and Lángi, with earlier work of Santaló, Hann and
Hug credited. We answer their explicit Question 1; we do not determine
the global supremum or answer the separate surface mean conjecture.

#### AI Usage.

OpenAI Dot found the hexagon and derived the exact polygon calculation
and smoothing argument.

#### AI Reviewers.

Independent review checked the primary definition, strict extrema,
rational area calculation and Fatou argument.
