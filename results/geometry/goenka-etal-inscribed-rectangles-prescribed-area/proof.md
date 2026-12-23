# The question

Goenka, Moore, Sun and White (Goenka et al. 2026, Lemma 3.5) proved that a centrally symmetric planar convex body of area one has an inscribed rectangle of any prescribed area up to $1/2$. In the paragraph following the lemma they conjectured this for all convex bodies; see the [2023 preprint, p. 13](https://arxiv.org/pdf/2309.12597v1#page=13), and the [published paper, p. 289](https://msp.org/pjm/2026/341-2/pjm-v341-n2-p.pdf#page=93). Here inscribed means that all four vertices are on the boundary. The classical theorem of Radziszewski, discussed by Brinkhuis (Brinkhuis 2016), gives one boundary-inscribed rectangle of area at least half. Shrinking it need not keep the vertices on the boundary.



**Theorem 1**. *Let $K\subset\mathbb R^2$ be a convex body. For every $0<R\le |K|/2$ there is a rectangle of area $R$ with all four vertices on $\partial K$. The factor $1/2$ cannot be increased. Moreover, every planar convex body has folding symmetry at least $4/9$ in the sense of (Goenka et al. 2026).*



# Parallel chords with fixed area

First suppose that $\partial K$ is smooth with positive curvature. For each $\theta$, take coordinates $x=p\cdot e_\theta,\ y=p\cdot n_\theta$, where $e_\theta=(\cos\theta,\sin\theta)$, $n_\theta=(-\sin\theta,\cos\theta)$. Let $f_\theta(y)$ be the length of the horizontal chord. It is strictly concave in the interior of the projection interval, zero at its endpoints, and smooth in the interior: the right endpoint is strictly concave, the left endpoint strictly convex, and the cuts there are transverse. Write $L_\theta$ for the maximum chord length.

For $0<\ell<L_\theta$, write $[y_-(\theta,\ell),y_+(\theta,\ell)]=\{y:f_\theta(y)\ge\ell\}$ and $H_\theta(\ell)=y_+-y_-$. The endpoint functions are smooth by the implicit function theorem, since the chord-length derivative is nonzero except at its unique maximum. The lower endpoint is convex and the upper endpoint concave as functions of the level, from concavity of $f_\theta$. Thus $H_\theta$ is concave, and $H_\theta'<0$. The two end chords of length $\ell$ form a parallelogram of area $\ell H_\theta(\ell)$.

Fix $\theta$. This product vanishes at both ends of its interval and has second derivative $2H_\theta'+\ell H_\theta''<0$. At its maximum $\ell_*$, the identity $H_\theta'(\ell_*)=-H_\theta(\ell_*)/\ell_*$ and concavity give $$H_\theta(t)\le H_\theta(\ell_*)(2-t/\ell_*),\qquad L_\theta\le2\ell_*.$$ Therefore the layer-cake formula gives $$|K|=\int_0^{L_\theta}H_\theta(t)\,dt
       \le 2\ell_*H_\theta(\ell_*).$$ For the fixed target $0<R<|K|/2$, let $\ell(\theta)$ be the smaller positive root of $\ell H_\theta(\ell)=R$. The derivative of the product is positive on that branch. Thus $\ell(\theta)$ is smooth and periodic.

# Aligning the midpoints

Let $M_\theta(\ell)$ be the area of $K$ in the strip between the two end chords, and put $B_\theta(\ell)=M_\theta(\ell)-\ell H_\theta(\ell)$. At fixed $\theta$, the moving endpoints of the strip integral give $M_\ell=\ell H_\ell$, so $B_\ell=-H$.

At fixed $\ell$, write $m_\pm$ for the $x$-coordinates of the two chord midpoints. Because $n_\theta'=-e_\theta$, the upper or lower cut $y=y_\pm$ has vertical velocity $\partial_\theta y_\pm+x$ in the current coordinates. Integrating along its chord gives the variation of the area below that cut. Indeed, after angular increment $t$ the cut is $y=(y_\pm(\theta+t,\ell)+x\sin t)/\cos t$; differentiation of the vertical slices gives this formula, with the chord endpoints a null set. Subtracting the variations of the two areas below the cuts, $$\partial_\theta M_\theta(\ell)
   =\ell(\partial_\theta H_\theta(\ell)+m_+-m_-),
 \qquad
 \partial_\theta B_\theta(\ell)=\ell(m_+-m_-).$$ Now the periodic function $J(\theta)=B_\theta(\ell(\theta))+R\log\ell(\theta)$ satisfies $$J'(\theta)=\ell(\theta)(m_+-m_-),$$ since $B_\ell+R/\ell=0$ at the selected root. At a maximum of $J$, the chord midpoints have the same $x$-coordinate. The parallelogram is therefore a rectangle of area $R$.

For arbitrary $K$, approximate its support function by smooth rotation averages and add a small disk to obtain smooth positive-curvature bodies $K_j$ tending to $K$. Choose relative areas $\alpha_j<1/2$ tending to $R/|K|$ and rectangles of area $\alpha_j|K_j|$. A subsequential limit of their ordered vertices is a nondegenerate rectangle of area $R$. Its vertices lie on $\partial K$: every compact ball in $\operatorname{int}K$ lies in $\operatorname{int}K_j$ for all sufficiently large $j$, by uniform convergence of support functions. This proves the result including $R=|K|/2$.

To see sharpness, consider a triangle. By the pigeonhole principle two vertices of any boundary-inscribed rectangle lie on one triangle side. They are adjacent, since a supporting line cannot contain a rectangle diagonal. For triangle base length $L$ and altitude $h$, the opposite rectangle side at distance $t$ has length at most $L(1-t/h)$. The rectangle’s area is at most $Lt(1-t/h)\le Lh/4=|K|/2$.

# A folding consequence

Normalize $|K|=1$ and use the rectangle of area $4/9$. Lemma 3.6 of (Goenka et al. 2026), already valid for arbitrary $K$, guarantees that one of its four exterior caps has area at least $$\tfrac14\bigl(\sqrt{1-2(4/9)}+1-4/9\bigr)=\tfrac29 .$$ The authors use this estimate to prove $4/9$ folding symmetry in their centrally symmetric case. Here their argument needs no such restriction.

Put the rectangle at $[0,w]\times[-h,0]$, with the selected cap above $y=0$. The cap lies in $0\le x\le w$. Indeed, a point with $x<0,\ y>0$, joined to $(0,-h)$, gives a point of $K$ with $x<0,\ y=0$. A supporting line at the boundary vertex $(0,0)$, between that point and $(w,0)$, would have to be horizontal, contradicting points above and below it. The right side and points with $y=0$ follow by the same argument. Let $T$ be the greatest cap height. If $T\le h$, reflect the cap into the rectangle across $y=0$. If $T>h$, fold the portion above $y_0=(T-h)/2$ across $y=y_0$. In every affected vertical fiber the reflected heights lie between $-h$ and $y_0$, inside the fiber. The triangle with the cap’s base and a topmost point has area $wT/2$; at most $wy_0$ of that area lies below the fold. Hence the folded area is at least $w(T/2-y_0)=wh/2=2/9$ in this case too. The folding measure is twice that area, so it is at least $4/9$. We do not claim an exact minimum for folding symmetry.

# AI Usage

OpenAI Dot found the rotational strip-area potential, proved its first variation and the prescribed-area theorem, and checked the extension of the published folding argument to nonsymmetric bodies.

# AI Reviewers

A separate OpenAI review checked the exact original statement, the fixed-area branch, shape-derivative cancellation and limiting argument, as well as the triangular sharpness and the folding consequence.





Brinkhuis, Jan. 2016. “Inner and Outer Approximation of Convex Sets Using Alignment.” *Optimization Letters* 10: 1403–16. <https://doi.org/10.1007/s11590-015-0941-0>.





Goenka, Ritesh, Kenneth Moore, Wen Rui Sun, and Ethan Patrick White. 2026. “Axial Symmetry in Convex Bodies.” *Pacific Journal of Mathematics* 341 (2): 275–303. <https://doi.org/10.2140/pjm.2026.341.275>.




