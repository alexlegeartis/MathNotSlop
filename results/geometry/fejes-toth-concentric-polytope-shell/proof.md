# The question

Write $R(P)$ for the radius of a smallest enclosing ball and $r(P)$ for the radius of a largest enclosed ball. In 1948, Fejes Tóth proved concentricity for the separate problem of minimizing the ratio of *ellipsoid volumes*. He left the corresponding problem for sphere radii undecided (Fejes Tóth 1948, 226):

> Among convex polyhedra with a prescribed number $n\ge4$ of vertices or facets, do the balls giving the minimum possible $R(P)/r(P)$ have the same center? (Paraphrased.) *László Fejes Tóth, [*On ellipsoids circumscribed and inscribed to polyhedra*](https://acta.bibl.u-szeged.hu/13573/1/math_011_fasc_004_225-228.pdf#page=2), 1948, p. 226*

The question is also explicit in the author-hosted English *Lagerungen* draft (Fejes Tóth, n.d., sec. 6, PDF p. 107).



**Theorem 1**. *Let $P$ be a full-dimensional convex polytope in $\mathbb R^d$, $d\ge2$. If a largest enclosed ball and a smallest enclosing ball have different centers, there is a projective image $P'$ of $P$ with the same face lattice and $$\frac{R(P')}{r(P')}<\frac{R(P)}{r(P)}.$$ Thus every minimizer at fixed vertex count or fixed facet count has concentric extremal balls. The same holds for any attained minimizer in a fixed combinatorial or projective class.*





*Proof.* Normalize the outer ball to $B(0,1)$. Rotate the first coordinate direction so that $B(ae_1,r)$ is a largest enclosed ball, where $a>0$ and $a+r\le1$. If $a+r<1$, put $s=r$. If $a+r=1$, choose $r\sqrt{1-a^2}<s<r$. In both cases $a+s<1$ and $s>r\sqrt{1-a^2}$.

Choose $t\in(a,1)$ with $$(t-a)(1-at)=s^2t.$$ Indeed the difference between the two sides equals $-as^2<0$ at $t=a$ and $(1-a)^2-s^2>0$ at $t=1$. With $x\in\mathbb R$, $y\in\mathbb R^{d-1}$, define $$T(x,y)=\left(\frac{x-t}{1-tx},\frac{\sqrt{1-t^2}}{1-tx}\,y\right).$$ Its inverse is the same formula with $-t$ in place of $t$. The identity $$1-\|T(x,y)\|^2
   = \frac{(1-t^2)(1-x^2-\|y\|^2)}{(1-tx)^2}$$ shows that $T$ maps the closed outer ball onto itself. Both denominators are positive there. On a segment $T$ reweights the barycentric coefficients by the positive denominators, and affine half-space inequalities pull back to affine half-space inequalities after multiplication by the denominator. Hence $P'=T(P)$ is a polytope with the same face lattice.

In coordinates $(X,Y)=T(x,y)$, the image of $B(ae_1,s)$ is described by $$[(1-at)X+t-a]^2+(1-t^2)\|Y\|^2\le s^2(1+tX)^2.$$ The mixed linear term vanishes by the equation defining $t$. The identities $$(1-at)^2-s^2t^2=(1-at)(1-t^2),\qquad
 s^2-(t-a)^2=\frac{s^2(1-t^2)}{1-at}$$ reduce the inequality to $$(1-at)X^2+\|Y\|^2\le \frac{s^2}{1-at}.$$ This ellipsoid lies in the unit ball: its largest semiaxis is $s/(1-at)<1$, since $s<1-a<1-at$. Thus the substitution indeed gives the whole stated ellipsoid. It contains the centered round ball of radius $s/\sqrt{1-at}$. Since $t>a$, $$\frac{s}{\sqrt{1-at}}>\frac{s}{\sqrt{1-a^2}}>r.$$ Consequently $r(P')>r$ while $R(P')\le1$, proving strict improvement. The argument applies to any choice of maximum enclosed ball, so no off-center one can occur at a minimizer. ◻



# Related Work

The proof uses a projective self-map of the outer ball, not the double polarity proof of the 1948 ellipsoid-volume theorem. No vertex or facet is required to touch either ball. We do not determine the minimum ratio or the minimizing combinatorial type. Targeted searches did not locate an earlier proof of the sphere-radii assertion. The 2023 English edition includes revised Notes (Fejes Tóth, Fejes Tóth, and Kuperberg 2023); only the publisher’s abstracts for the relevant chapters were accessible to us. No priority claim is made.

# AI Usage

OpenAI Dot found the ball-preserving projective transformation, derived the centering and strict radius improvement, checked the historical formulation, and drafted the note.

# AI Reviewers

A separate OpenAI review checked the source question, the equation for the transformation, the strict radius comparison including possible tangency, and preservation of the face lattice.





Fejes Tóth, László. 1948. “On Ellipsoids Circumscribed and Inscribed to Polyhedra.” *Acta Scientiarum Mathematicarum (Szeged)* 11 (4): 225–28. <https://acta.bibl.u-szeged.hu/13573/>.





———. n.d. “Lagerungen: English Translation Draft.” Author-hosted draft, Alfréd Rényi Institute of Mathematics. <https://www.renyi.hu/~gfejes/Book.pdf>.





Fejes Tóth, László, Gábor Fejes Tóth, and Włodzimierz Kuperberg. 2023. *Lagerungen: Arrangements in the Plane, on the Sphere, and in Space*. Vol. 360. Grundlehren Der Mathematischen Wissenschaften. Springer. <https://doi.org/10.1007/978-3-031-21800-2>.




