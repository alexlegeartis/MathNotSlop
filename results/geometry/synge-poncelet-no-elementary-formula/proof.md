# The question

In the final question of Problem B25, Croft, Falconer, and Guy attribute to Synge the question whether the limit *can be specified in finite terms (i.e., by a formula involving the vertices of $T_1$)* (Croft, Falconer, and Guy 1991, 77). The procedure takes the ordinary Euclidean incircle at each step. The phrase *finite terms* does not specify a class of allowed functions. We give a negative answer for elementary formulas, and rule out the larger class of differentially algebraic functions after the parametrization below. The statement is not about arbitrary special functions or arithmetic values at individual triangles.



**Theorem 1**. *Start from the isosceles triangle with vertices $(1,0)$ and $(-\cos A,\pm\sin A)$, where $0<A<\pi$. Let $X(A)$ be the horizontal coordinate of the iterated incircle-contact limit. The analytic function $X(A)$ is differentially transcendental over $\mathbb C(A)$. In particular no uniform elementary formula in the vertex coordinates gives the limit for all triangles.*



# Meromorphic representation

Index the initial triangle by $0$. Let $x_n,R_n,A_n$ be the horizontal circumcenter coordinate, circumradius, and apex angle. The old incenter is the new circumcenter, and the old base contact is the new apex, so the apex direction alternates by $(-1)^n$. The normals to the two equal sides are separated by $\pi-A_n$, giving $A_{n+1}=(\pi-A_n)/2$ by the inscribed angle theorem. Write $$\theta=\pi/6,\qquad z=A/2-\theta,\qquad t_n=(-1/2)^n,\qquad
  \phi_n=A_n/2=\theta+t_nz.$$ In apex-right coordinates with unit circumradius the incenter abscissa $u$ satisfies $u+\cos A=(1-u)\sin(A/2)$: these are its distances from the base and either equal side. Thus $u=2\sin(A/2)-1$ and the inradius-to-circumradius ratio is $2s(1-s)\le 1/2$ with $s=\sin(A/2)$. In particular the nested triangles converge to a point, with coordinate $\lim_n x_n$.

Let $P_n$ be the product of the three sines of the angles of triangle $n$. An angle $\alpha$ becomes $\alpha'=(\pi-\alpha)/2$ at the opposite contact; hence $\sin\alpha=2\sin\alpha'\cos\alpha'$ and $\sin(\alpha/2)=\cos\alpha'$. The identity $r/R=4\prod_\alpha\sin(\alpha/2)$ gives $R_{n+1}/R_n=P_n/(2P_{n+1})$ and $R_n=2^{-n}P_0/P_n$. In the isosceles case $P_n=2\sin\phi_n\cos^3\phi_n$. Summing the increments $x_{n+1}-x_n=(-1)^n R_n(2\sin\phi_n-1)$ yields $$X(A)=P_0 S(z),\qquad S(z)=\sum_{n\ge0}t_n g(t_n z),\qquad
 g(z)=\frac{2\sin(\theta+z)-1}{2\sin(\theta+z)\cos^3(\theta+z)}.$$ The series is meromorphic on $\mathbb C$: on each compact disk, its tail is holomorphic and normally convergent since $g(0)=0$ and $t_n$ decays geometrically. Reindexing twice gives $$\label{eq:shift}
 4zS(4z)-zS(z)=4z g(4z)-2z g(-2z).$$

# The dyadic residue

Write $z_m=\pi m/6$. A possible pole requires $m\equiv 2\pmod3$. For such $m$, let $k=v_2(|m|)$. The sine in summand $n$ vanishes precisely when $m/(-2)^n\equiv-1\pmod6$, namely at $n=k$. The cosine vanishes precisely when $m/(-2)^n\equiv2\pmod6$, namely at $0\le n<k$. For $n\le k-2$ the latter quotient is $8\pmod{12}$ and the sine there is $-1$; for $n=k-1$ it is $2\pmod{12}$ and the sine is $1$.

At a sine zero the residue of $(2\sin\phi-1)/(2\sin\phi\cos^3\phi)$ is $-1/2$. At a cosine zero, with local coordinate $w$ and sine $\epsilon=\pm1$ at the zero, its expansion is $$(\tfrac12-\epsilon)w^{-3}
  +\tfrac{1-\epsilon}{2}w^{-1}+O(w).$$ Indeed the denominator is $-2w^3(1-w^2+O(w^4))$ and the numerator is $2\epsilon-1-\epsilon w^2+O(w^4)$. The scaled summand $t_ng(t_nz)$ keeps the simple residue and multiplies the triple coefficient by $4^n$. Thus at an even $m\equiv2\pmod3$ the triple coefficients sum to $-\tfrac12 4^{k-1}+\tfrac32\sum_{n=0}^{k-2}4^n=-\tfrac12$ and the residue is $k-\tfrac32$. There is no double term. At an odd $m\equiv2\pmod3$ only the sine residue remains.

Set $$H(z)=-\frac{\cos(z-\pi/3)}{2\sin^3(z-\pi/3)},\qquad
 V(z)=z(S(z)-H(z)).$$ The poles of $H$ are exactly the even $z_m$ above, and the only principal-part term there is $-\tfrac12(z-z_m)^{-3}$. Thus $V$ has simple poles, with residue $z_m(v_2(m)-\tfrac32)$ at each positive even $m\equiv 2\pmod3$.

# Scaling excludes differential algebraicity

Let $D=z\,d/dz$, let $\sigma f(z)=f(4z)$, and put $K=\bigcup_{j\ge0}\mathbb C(z,e^{iz/4^j})$. The maps $D,\sigma$ commute, and $\sigma$ is an automorphism of $K$. Its only invariant global meromorphic functions are constants, by their Laurent expansions at zero. By <a href="#eq:shift" data-reference-type="eqref" data-reference="eq:shift">[eq:shift]</a>, $\sigma(V)-V=b\in K$.



**Lemma 1**. *If a meromorphic $y$ satisfies $\sigma(y)-y=b\in K$ and is differentially algebraic over $K$, then $L(D)y\in K$ for some nonzero $L\in\mathbb C[t]$.*





*Proof.* Fix an order $r$ with a nonzero polynomial relation in $(y,Dy,\ldots,D^ry)$. Choose one, $P(Y)$, with smallest leading monomial in graded lexicographic order, and normalize its leading coefficient to one. Write $B_i=D^ib$. Applying $\sigma$ to the relation shows that $P^\sigma(Y+B)$ is another relation with the same leading monomial and coefficient, so minimality forces the polynomial identity $P^\sigma(Y+B)=P(Y)$. Here $P^\sigma$ means applying $\sigma$ to its coefficients.

If $P_d$ is the homogeneous top-degree part, $P_d^\sigma=P_d$ and its coefficients are constant. The terms of degree $d-1$ give $$\sum_i B_i\partial_iP_d=P_{d-1}-P_{d-1}^\sigma.$$ At least one partial derivative is nonzero as $d\ge1$. Extract the coefficient of a monomial occurring in such a derivative to obtain $L(D)b=f-\sigma(f)$ for some $f\in K$ and nonzero $L\in\mathbb C[t]$. Then $L(D)y+f$ is $\sigma$-invariant and hence constant. ◻



Suppose now that $f=L(D)V\in K$, with $L$ of degree $r$ and leading coefficient $c\ne0$. At an even pole $z_m$ above, the coefficient of $(z-z_m)^{-r-1}$ in $f$ is $$c(-1)^r r!\,z_m^{r+1}\bigl(v_2(m)-\tfrac32\bigr).$$ This follows by differentiating the simple pole $r$ times; at each step only multiplication by the constant term $z_m$ contributes to the highest pole order.

Fix $j$ so that $f=R(z,e^{iz/4^j})$ with $R$ rational, and set $a=2j+2$. For positive $m=2^a u$ with $u\equiv2\pmod3$, the exponential at $z_m$ is the fixed value $\omega^2$, where $\omega=e^{2\pi i/3}$. On this progression each fixed Laurent coefficient of $f$ is a rational function of $z_m$ apart from finitely many $m$. In fact, factor its polynomial denominator as $(Y-\omega^2)^h Q(X,Y)$ with $Q(X,\omega^2)$ a nonzero polynomial. Taylor expansion in $z-z_m$ then gives a denominator with fixed order $h$ and nonzero leading term except at the finitely many roots of $Q(X,\omega^2)$. Taylor coefficients before division are polynomials in $z_m$, and division makes them rational.

Divide the specified Laurent coefficient by $c(-1)^r r! z_m^{r+1}$. The resulting rational function would have to equal $a-\tfrac32$ for infinitely many odd $u\equiv2\pmod3$, so it would be identically constant. The choices $u=2^{2\ell+1}$ lie in the same progression and have unbounded valuations, a contradiction.

Thus $V$ is differentially transcendental over $K$. The angle parametrization is affine, the derivative $D$ gives the same differential algebraicity over $K$ as $d/dz$, and $X(A)=P_0(V/z+H)$ with $P_0,H\in K$. This proves the theorem. The vertex coordinates are trigonometric polynomials in $z$, so any elementary formula in them would give a differentially algebraic germ in $z$.

# Related work

Croft, Falconer, and Guy cite Problem 69 of Moser and Pach’s 1985 mimeographed notes (Croft, Falconer, and Guy 1991, xi); we use the directly verified 1991 formulation. The Rutgers archive lists the later 1993 report as paper only (Moser and Pach 1993). Ismailescu and Jacobs give the contact angle recurrence and repeat Synge’s question as unresolved (Ismailescu and Jacobs 2006, sec. 2, p. 172). Downes gives an isosceles recurrence for an adjacent nested-triangle problem (Downes 2015), which he describes as an angle-bisector construction in a later account.

In a particularly close projective construction, Halbeisen and Hungerbühler start with the circumcircle $G_0$ and incircle $G_1$, then use the exponential pencil of tangent conics, obtaining an algebraic dilation center (Halbeisen and Hungerbühler 2018, sec. 5). The first contact triangle agrees with ours, but the next conic $G_2=G_1G_0^{-1}G_1$ is generally not a circle. For a unit circumcircle and incenter $(h,0)$, its $x^2,y^2$ coefficients are $1-h^2,1$. It is therefore a different iteration when $h\ne0$. The scaling lemma above is included in elementary form; see (Dreyfus, Hardouin, and Roques 2018, Proposition 2.6) for a general additive difference–differential criterion.

# AI Usage

OpenAI Dot derived the meromorphic series from the contact dynamics and proved the dyadic residue obstruction to differential algebraicity.

# AI Reviewers

An independent OpenAI reviewer checked the source scope, contact dynamics, pole coefficients, difference–differential argument, and distinction from the projective conic iteration.





Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991. *Unsolved Problems in Geometry*. Springer. <https://doi.org/10.1007/978-1-4612-0963-8>.





Downes, Rob. 2015. “A Recurrence Relation for the Limit Point of Nested Triangles.” *The Mathematical Gazette* 99 (545): 323–25. <https://doi.org/10.1017/mag.2015.41>.





Dreyfus, Thomas, Charlotte Hardouin, and Julien Roques. 2018. “Hypertranscendence of Solutions of Mahler Equations.” *Journal of the European Mathematical Society* 20: 2207–38. <https://doi.org/10.4171/JEMS/810>.





Halbeisen, Lorenz, and Norbert Hungerbühler. 2018. “The Exponential Pencil of Conics.” *Beiträge Zur Algebra Und Geometrie* 59: 549–71. <https://doi.org/10.1007/s13366-017-0375-1>.





Ismailescu, Dan, and Jacqueline Jacobs. 2006. “On Sequences of Nested Triangles.” *Periodica Mathematica Hungarica* 53: 169–84. <https://doi.org/10.1007/s10998-006-0030-3>.





Moser, William, and János Pach. 1993. “Research Problems in Discrete Geometry: Packing and Covering.” 93-32. DIMACS. <https://archive.dimacs.rutgers.edu/TechnicalReports/abstracts/1993/93-32.html>.




