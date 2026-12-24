# A balanced-network obstruction to trapezoid tilings

## Source and statement

I. S. Zverev, *Dissections of trapezoids into trapezoids homothetical to trapezoids in a given family*, Sbornik: Mathematics 210(2) (2019), 245–271, [DOI 10.1070/SM9014](https://doi.org/10.1070/SM9014), Theorem 5 (p. 248), Conjecture 1 (p. 249). [Author's Russian arXiv v1](https://arxiv.org/pdf/1709.02773#page=5), submitted 8 Sep 2017, printed p. 5. Conditions below directly verified by PDF image; text extraction alone loses overbars. [English primary, p. 249](https://www.mathnet.ru/links/e115a66a7a422e35def88dd5ce58b664/sm9014_eng.pdf#page=5). Let $F=\mathbb Q(\sqrt d)$, $d>0$ rational nonsquare, and the bar its other embedding. Write $T(x)$ for the height-one isosceles trapezoid with horizontal bases $x+1,x-1$ ($45^\circ$ acute angles). Put $G(x)=(x-1)/(x+1)$. For $1<\bar a<a$, the source originally asserts that
\[
1<\bar b<b,\qquad \bar b/b\ge\bar a/a,\qquad
\frac{\log G(b)}{\log G(\bar b)}\ge\frac{\log G(a)}{\log G(\bar a)}
\tag{1}
\]
suffices for a finite dissection of $T(b)$ by homotheties of $T(a)$. The original Theorem 5 proves necessity only for its trivial dissections; the conjecture asks sufficiency for arbitrary homothetic tilings. Negative homotheties (inverted tiles) allowed. We prove a new necessary inequality for **all** such tilings, and refute the actual conjecture, even with both nontrivial inequalities made strict if desired. No unrelated similitude or arbitrary rotation claim.

## 1. Network with exact taper balance

Assume such a tiling, with host base heights 0 and 1 and longer base at 0. This uses Zverev's Section 3 horizontal-cut network (following Kenyon), with an additional geometric balance. A cut is a maximal connected component of the union of horizontal bases of all tiles. Every tile gives one edge, from its lower cut $u$ to its upper cut $v$, irrespective of whether the tile is upright or inverted; parallel edges are allowed. Set $\sigma_e=+1$ for upright and $\sigma_e=-1$ for inverted, so a tile of height $h$ has lower and upper widths $(a+\sigma_e)h$ and $(a-\sigma_e)h$. The signed taper is $\sigma_e$; ordinary width as a function of height inside the tile has derivative $-2\sigma_e$.

At an internal cut $I$ at height $y_0$, lower bases of tiles above and upper bases of tiles below partition $I$ on their respective sides, up to contacts of zero length. Indeed away from the finitely many vertices and nonhorizontal edge crossings at height $y_0$, a base on one side must be paired with a horizontal base on the other: otherwise a tile crossing the line has an interior neighborhood overlapping the first tile. Thus the actual vertical heights satisfy the ordinary horizontal length-conservation equations. There are edges to both higher and lower cuts at every internal cut, so every vertex reaches both outer cuts by monotonically increasing/decreasing paths; the underlying graph is connected.

Here is exact extra balance, including any T junctions. Write $I=[l,r]\times\{y_0\}$ and choose $l'<l<r<r'$ in the adjoining gaps between this component and any other component on this same row (unbounded gaps allowed). Choose $l',r'$ avoiding all intersections of nonhorizontal host or tile edges with that row. Clip the host and all tiles by the vertical slab $l'\le x\le r'$. The clipped host and all clipped tiles with no base on $I$ have horizontal width functions affine across an open neighborhood of $y_0$: no vertex of those clipped polygons is on that row, since original tile vertices lie on bases, all other cuts lie outside the slab at that row, and new clipped vertices come from selected vertical lines crossing nonhorizontal edges away from the row. If an intersection is empty nearby its width is zero; if a tile clips to a lower-dimensional set its width is identically zero near that internal row, unless it overlaps the clipping line horizontally, excluded by the chosen nonvertex row. Tiles with a base on $I$ are unaffected by the slab sufficiently close to the row because their base endpoints have a positive margin to both sides of the slab. They contribute slopes $-2\sigma_e$ on the respective sides of the row and zero width on their absent side. The sum of the clipped tile widths equals the clipped host width at all generic heights near $y_0$, by the dissection. Therefore the sums of $\sigma_e$ for edges up out of the cut and edges up into the cut are equal. At the bottom cut, all tiles present for sufficiently small positive heights touch the bottom, so the slope $-2$ of the host width shows $\sum_{\rm up,out}\sigma_e=1$. Analogously $\sum_{\rm up,in}\sigma_e=1$ at the top. If the slab is chosen by a boundary cut endpoint on a sloping host edge, the boundary only enters the argument through the clipped host width, which is still affine near the internal row.

Let $P,N$ denote bottom and top, respectively. Define the symmetric **unweighted** graph Laplacian $L$ (with multiplicity), and skew $K$ by adding $K_{uv}=-\sigma_e$, $K_{vu}=+\sigma_e$ for each oriented edge $u\to v$. The diagonal signed-divergence matrix is $D_{PP}=1,D_{NN}=-1$ and zero elsewhere, by the preceding balance. Then
\[
M_x=xL+K+D
\tag{2}
\]
is exactly the network matrix: the upward row weight is $x+\sigma_e$, and the downward row weight $x-\sigma_e$. For example at its tail $u$ the diagonal adds $x+\sigma_e$ and the off-diagonal subtracts it. For the actual dissection $x=a$, the cut heights give $w_P=0,w_N=1$ and $(M_aw)_v=0$ at every interior cut by the equality of its two sums of base lengths. The top current $(M_aw)_N$ equals the top outer width $b-1$.

## 2. Concavity obstruction

For any $x>0$, define $w=w(x)$ by the Dirichlet system $w_P=0,w_N=1$ and $(M_x w)_I=0$, with $I$ the interior cuts. This is uniquely solvable because $L_I$ is positive definite (Dirichlet quadratic form on a connected graph) and $K_I$ is skew, so $xL_I+K_I$ is invertible. Thus $w(x)$ and $B(x)=1+(M_xw(x))_N$ are rational functions with rational coefficients, continuous at all $x>0$. We have $B(a)=b$ and $B(\bar a)=\bar b$ by conjugation in $F$, with no geometric embedding of the conjugated network required. As $D_{NN}=-1$ and the bottom value is zero,
\[
w^TM_xw=(M_xw)_N=xw^TLw-1,\qquad B(x)=xw^TLw.
\tag{3}
\]
For $x>1$ all row edge weights $x\pm1$ are positive. The maximum principle gives $0\le w_v\le1$, so $(M_xw)_N=\sum_y c_{Ny}(1-w_y)\ge0$. By continuity $B(1)\ge1$. We do not assume strict positivity of the network at $x=1$.

Let $w^0$ be the ordinary $L$-harmonic Dirichlet potential with the same boundary. Write $\eta=w-w^0$, which is zero on the boundary, and set
\[
A=L_I^{-1/2}K_I L_I^{-1/2},\quad
f=L_I^{-1/2}(Kw^0)_I,\quad y=L_I^{1/2}\eta_I.
\]
On the interior, $(xI+A)y=-f$. Also
\[
w^TLw=E_0+\|y\|^2,\quad E_0=(w^0)^TLw^0,
\]
since the cross-term is zero by harmonicity and zero boundary values. $A$ is real skew, and
\[
\|y\|^2=f^T(x^2I-A^2)^{-1}f=\sum_j \frac{c_j}{x^2+\lambda_j^2}
\]
where $\lambda_j^2\ge0$ are eigenvalues of $-A^2$ and $c_j\ge0$ squared projections of $f$. The empty interior case has an empty sum. Consequently
\[
g(s)=\sqrt s\,B(\sqrt s)=sE_0+\sum_j c_j\,s/(s+\lambda_j^2)
\tag{4}
\]
is concave on $s>0$ (a zero $\lambda_j$ gives a constant summand). As $1<\bar a^2<a^2$ and $g(1)\ge1$, chord concavity gives
\[
\bar a\bar b \ \ge\ 1+\frac{\bar a^2-1}{a^2-1}(ab-1),\qquad
\frac{\bar a\bar b-1}{\bar a^2-1}\ge\frac{ab-1}{a^2-1}.
\tag{5}
\]
The heart is taper conservation, letting the original directed potential system become a skew perturbation of a symmetric Dirichlet system; the squared-resolvent yields a concave Stieltjes expression.

## 3. Exact full counterexample, also interior to the inequalities

Choose any $t\in F$ with $0<\bar t<t<1$, for instance $t=(3+\sqrt2)/6$. Put $C(z)=(1+z)/(1-z)$, $a=C(t^2)$, $b=C(t^3)$. Since $C$ is increasing on $(0,1)$, the two order requirements hold. The logs in (1) compare $\log(t^3)/\log(\bar t^3)$ to $\log(t^2)/\log(\bar t^2)$ and are exactly equal. Further
\[
\frac{b}{a}=1-\frac{2t^2}{(1+t+t^2)(1+t^2)}.
\]
This strictly decreases for $0<t<1$: writing $Q=(1+t+t^2)(1+t^2)$, the positive factor in the derivative of $t^2/Q$ is $2Q-tQ'=2(1-t^4)+t(1-t^2)>0$. Therefore $b/a<\bar b/\bar a$, or $\bar b/b>\bar a/a$. Finally
\[
\frac{ab-1}{a^2-1}=\frac{(1+t)^2}{2(1+t+t^2)}=\frac12+\frac{t}{2(1+t+t^2)},
\]
which strictly increases for $0<t<1$. The corresponding conjugate expression is strictly smaller, violating (5). This refutes the exact 2017/2019 conjecture.

If strictness in the logarithmic inequality is desired too, add the same sufficiently small positive rational $\epsilon$ to $b$ and $\bar b$ (replace $b$ by $b+\epsilon$). The already strict cone and (5)-violation persist. Put $J(x)=\operatorname{arccoth}x$. The derivative of $\log[J(b+\epsilon)/J(\bar b+\epsilon)]$ is
\[
-\frac{1}{((b+\epsilon)^2-1)J(b+\epsilon)}
+\frac{1}{((\bar b+\epsilon)^2-1)J(\bar b+\epsilon)}>0:
\]
indeed $x\mapsto (x^2-1)J(x)$ has derivative $2xJ(x)-1>0$ since $J(x)=\int_x^\infty du/(u^2-1)>1/x$. The ratio $J(b+\epsilon)/J(\bar b+\epsilon)$ is exactly the source log ratio. Thus for any sufficiently small rational $\epsilon>0$ the same obstruction refutes the strict version as well.


