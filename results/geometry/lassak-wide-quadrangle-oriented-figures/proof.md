# Questions

Lassak asks for the largest equilateral triangle and square that fit “of any given direction of a side” in every planar convex body of unit minimum width (Lassak 2017, 23). This means each orientation separately, with translation allowed. He gives the two constants above as conjectures, and proposes the equilateral triangle as worst host in both cases. In a separate paragraph on the same page, he conjectures that his width example is optimal for quadrangles inscribed in the unit-width disk. The printed expression $(8/9)\sqrt3$ there is larger than the disk’s diameter; the decimal $0.7698$ and the construction on p. 24 both give $4/(3\sqrt3)$, which is the value we prove.

# The widest quadrangle

Let $w(K)$ be the minimum over unit directions of the distance between the corresponding parallel support lines of $K$. A polygon attains its minimum width at a normal to a side: between consecutive side normals and their negatives the two support vertices are fixed, so the positive directional width is a function with second derivative equal to minus itself.



**Theorem 1**. *For the closed disk $D$ of radius $1/2$, $$\max\{w(P):P\subset D,\ P\text{ is a polygon with at most four vertices}\}
   =\frac{4}{3\sqrt3}.$$ Put $u=\arcsin\sqrt{2/3}$. Up to cyclic relabeling and reversal, the cyclic maximizers have consecutive circular half-gaps $u,u,c,d$, with $c,d>0$, $c,d\leq u$, and $c+d=\pi-2u$.*





*Proof.* A positive-area polygon can be enlarged to a cyclic one: choose an interior point $p$ and extend each ray from $p$ through a vertex to the circle. An expression of $p$ as a convex combination of the old vertices, with weights divided by the respective extension factors and renormalized, places $p$ in the new hull. That hull contains the old vertices. We may pad a cyclic triangle by a fourth circular point, so it suffices to study cyclic quadrangles.

Write $a,b,c,d>0$ for their consecutive half-gaps, summing to $\pi$. We can arrange $a\geq c$ and $b\geq d$: a two-step cyclic shift interchanges both opposite pairs, and reversal fixing the first edge interchanges $b,d$ only. Set $$s=\sin(a+b)=\sin(c+d),\qquad t=\sin(b+c)=\sin(a+d).$$ Since $c+d\leq\min(b+c,a+d)\leq\pi/2$, we have $s\leq t$. Also $\sin a\geq\sin c$ and $\sin b\geq\sin d$, since each opposite pair sums to less than $\pi$.

The four side-normal widths are $$\max(s\sin b,t\sin d),\quad \max(s\sin a,t\sin c),\quad
 \max(t\sin b,s\sin d),\quad \max(t\sin a,s\sin c).$$ For example, the first is the greater of the distances to the line of the first side from the two other vertices. Those distances are $(\cos a-\cos(a+2b))/2$ and $(\cos a-\cos(a+2d))/2$. The third displayed width dominates the first, and the fourth dominates the second. It remains to compare two maximizing terms, one from each of the first two maxima.

Two $t$ terms give a minimum at most $\sin(\pi/4)$, since $c+d\leq\pi/2$. Two $s$ terms give at most $F(a+b)$, where $F(z)=\sin z\sin(z/2)$, by the concavity of sine. In the mixed case $s\sin b,t\sin c$, if $b+c\leq\pi/2$ the bound is again $\sin(\pi/4)$; otherwise use $s\leq t$ and concavity to bound the minimum by $F(b+c)$. The other mixed case uses $a+d$ in place of $b+c$. On $[0,\pi]$, $F(z)=2x^2\sqrt{1-x^2}$ with $x=\sin(z/2)$, and its unique maximum is $4/(3\sqrt3)$ at $z=2u$.

Equality in the two-$s$ case requires $a=b=u$. Equality in the first mixed case requires $b=c=u$ and $s=t$, so $a=c$ by strict decrease of sine on $[2u,\pi]$. The other mixed case is symmetric. Conversely, for $a=b=u$ and $c,d\leq u$, the first two widths are at least $\sin(2u)\sin u$ and the remaining widths dominate them. For example $c=d=(\pi-2u)/2$ is admissible. This proves both assertions. ◻



By the disk reduction of Gritzmann and Lassak (Gritzmann and Lassak 1989, Theorem, part (2)), this also gives $\Lambda_4(\mathcal M^2)=4/(3\sqrt3)$ for the class $\mathcal M^2$ of centrally symmetric planar convex bodies.

# Translation with the orientation fixed

Write $h_K$ for the support function. Let $T$ be a fixed convex template containing the origin in its interior. The condition $x+sT\subset K$ is just $$x\cdot v\leq h_K(v)-s h_T(v)\qquad(v\in S^1).$$ By planar Helly and the alternative for linear inequalities, these inequalities have a common solution if and only if $$\label{eq:balance}
  \sum_i\alpha_i h_K(v_i)\ \geq\ s\sum_i\alpha_i h_T(v_i)$$ for every at-most-three-term balance $\sum_i\alpha_i v_i=0$, with $\alpha_i\geq0$ and $\sum_i\alpha_i=1$. Indeed the four coordinate halfplanes bound the feasible set, so finite intersection suffices, and Helly reduces each finite collection to triples. There are just two types of tests: opposite directions (to which any collinear balance reduces), or a positive spanning triple of noncollinear directions.

A positive spanning triple selects the circumscribed triangle $S$ given by those three support lines. With edge lengths $\ell_i$, area $A$, and longest edge $L$, its balance weights are proportional to $\ell_i$, because rotating the directed boundary edges gives $\sum_i\ell_i v_i=0$. The signed area identity and the side-normal width criterion give $$\label{eq:triangle}
  \sum_i\ell_i h_K(v_i)=2A,\qquad
  w(S)=2A/L\geq w(K).$$ The optimal scale for each prescribed template is the minimum over padded three-term balances of the ratio in <a href="#eq:balance" data-reference-type="eqref" data-reference="eq:balance">[eq:balance]</a>. The set of balances is compact and the denominator is strictly positive; in particular this minimum is attained.



**Theorem 2**. *For each $w>0$, every planar convex body of width $w$ contains an equilateral triangle of altitude $w/2$ in each prescribed orientation. For all $a,b>0$ it also contains, in each prescribed orientation, a rectangle of side lengths $sa,sb$, where $$s=\frac{w}{\sqrt{a^2+b^2+\sqrt3\,ab}}.$$ Both guarantees are sharp, and the equilateral triangle is the only host with a worst orientation achieving the corresponding universal value.*





*Proof.* For the equilateral template, the classical Blaschke inradius inequality $r(K)\geq w/3$ gives the guarantee. For completeness, with $T$ the unit disk, the opposite-direction tests allow $s=w/3$, and <a href="#eq:triangle" data-reference-type="eqref" data-reference="eq:triangle">[eq:triangle]</a> yields $2A/(\sum\ell_i)=w(S)L/(\sum\ell_i)\geq w/3$. An equilateral triangle of altitude $w/2$ has circumradius $w/3$. In the equilateral host of altitude $w$, use the inverted template: its centered supports in the three host normal directions are $2h/3$ (altitude $h$), against the host values $w/3$. The equal-weight balance yields $h\leq w/2$.

Now fix orthogonal side directions $e,f$ for the centered rectangle $T$ of lengths $a,b$, respectively, and put $M=\sqrt{a^2+b^2+\sqrt3\,ab}$. The strip tests allow $s=w/M$ strictly, since every directional width of $T$ is at most $\sqrt{a^2+b^2}<M$. For a circumscribed triangle $S$, write $W_g=h_S(g)+h_S(-g)$ for its directional width in direction $g$. By rotating edge directions to their normals and summing the absolute coordinate variation around the triangle, $$\sum_i\ell_i h_T(v_i)=a W_f+b W_e .$$ Choose directed sides $p,q$ of $S$ attaining the projections $W_f=p\cdot f$, $W_e=q\cdot e$. The determinant identity $$(a p\cdot f+b q\cdot e)^2+(a p\cdot e-b q\cdot f)^2
 \leq a^2|p|^2+b^2|q|^2+2ab|\det(p,q)|$$ follows by expansion. Both lengths are at most $L$, and $|\det(p,q)|\leq\sqrt3 L^2/2$: for a side of length $t\leq L$, the two other side lengths give altitude at most $\sqrt{L^2-t^2/4}$, and $t\sqrt{L^2-t^2/4}$ is increasing for $0\leq t\leq L$. Thus $aW_f+bW_e\leq LM$. Equations <a href="#eq:balance" data-reference-type="eqref" data-reference="eq:balance">[eq:balance]</a> and <a href="#eq:triangle" data-reference-type="eqref" data-reference="eq:triangle">[eq:triangle]</a> give the guaranteed scale.

For sharpness take an equilateral $S$. Choose adjacent directed sides and the handedness of the orthogonal frame so the signed determinant term is positive in the expanded identity. As the frame rotates, $a p\cdot f+b q\cdot e$ is a sinusoid with amplitude $LM$ by that identity. At a maximizing frame $aW_f+bW_e=LM$, and the three-side test forbids any larger scale.

Finally, for the equilateral template to attain the universal worst value, $K$ must have inradius exactly $w/3$. An attained minimizing balance in the disk test then has an equilateral circumscribed triangle and $w(S)=w(K)$, since its perimeter is $3L$. For the rectangle, worst-value equality likewise forces equality in the determinant bound and $w(S)=w(K)$; opposite pairs are strict in both tests. The triangle $S$ is again equilateral, as equality in $t\sqrt{L^2-t^2/4}$ requires $t=L$ and both other sides have length $L$. In each side-normal direction, a body inside $S$ with width $w(S)$ must contain the unique opposite vertex of $S$. Hence $K=S$. Minimizing over orientations does not lose attainment, by the same compact balance test together with compactness of the set of frames. ◻



For the square $a=b=1$, the coefficient is $1/\sqrt{2+\sqrt3}=\sqrt{2-\sqrt3}$. Eggleston’s older bound $4-2\sqrt3$ permits the square’s orientation to be chosen after the host is given (Eggleston 1959). The equilateral-template lower bound above is a direct consequence of Blaschke’s inequality (Blaschke 1916), not a new inradius result.

#### Scope.

The maximum and sharp guarantees use the usual compact convex body convention. If one admits nonclosed hosts but still asks for closed figures, the same constants are sharp suprema. All strictly smaller scales fit, by contraction from the closure about an interior point; open equilateral hosts fail at equality in the corresponding sharp orientations. We have not addressed the neighboring hexagon and octagon questions or the unrestricted-class value of $\Lambda_4$.

# AI Usage

OpenAI Dot developed the four-gap argument and cyclic equality analysis, and used a three-support translation test to derive and sharpen the prescribed-orientation rectangle bound. It checked the printed normalization against Lassak’s construction and gave the direct classical reduction for the equilateral template.

# AI Reviewers

An independent OpenAI reviewer checked the official source, all gap cases and equality, the Helly and linear-alternative tests, the rectangle determinant and sharpness, and the compact versus nonclosed scope.



9 M. Lassak, *Approximation of convex bodies by polytopes with respect to minimal width and diameter*, Colloq. Math. 149 (2017), 21–32. [DOI](https://doi.org/10.4064/cm6856-7-2016); [original p. 23](https://www.impan.pl/shop/en/publication/transaction/download/product/92128#page=3).

P. Gritzmann and M. Lassak, *Estimates for the minimal width of polytopes inscribed in convex bodies*, Discrete Comput. Geom. 4 (1989), 627–635. [DOI](https://doi.org/10.1007/BF02187752).

H. G. Eggleston, *Squares contained in plane convex sets*, Quart. J. Math. 10 (1959), 261–269. [DOI](https://doi.org/10.1093/qmath/10.1.261).

W. Blaschke, *Kreis und Kugel*, Veit, Leipzig, 1916.







Blaschke, Wilhelm. 1916. *Kreis Und Kugel*. Leipzig: Veit.





Eggleston, H. G. 1959. “Squares Contained in Plane Convex Sets.” *The Quarterly Journal of Mathematics* 10: 261–69. <https://doi.org/10.1093/qmath/10.1.261>.





Gritzmann, Peter, and Marek Lassak. 1989. “Estimates for the Minimal Width of Polytopes Inscribed in Convex Bodies.” *Discrete & Computational Geometry* 4: 627–35. <https://doi.org/10.1007/BF02187752>.





Lassak, Marek. 2017. “Approximation of Convex Bodies by Polytopes with Respect to Minimal Width and Diameter.” *Colloquium Mathematicum* 149 (1): 21–32. <https://doi.org/10.4064/cm6856-7-2016>.




