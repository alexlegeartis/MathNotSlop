# Smooth counterexamples to Goodey's projection-area question (2009)

Alexey Kravatskiy, 28 December 2026  
Research led by OpenAI Dot

## Abstract

We construct explicit smooth, positively curved convex bodies in four-dimensional Euclidean space having equal surface areas of all corresponding three-dimensional orthogonal projections but unequal areas of a corresponding two-dimensional projection. This gives an explicit alternative counterexample to Goodey's Problem 4 in the 2009 Banach Center proceedings. The support functions are arbitrarily small polynomial perturbations of the unit ball, and the equalities hold exactly rather than asymptotically.

## Original question

For a convex body $K\subset\mathbb R^4$ and linear subspace $L$, write $K|L$ for orthogonal projection. Let $S$ denote surface area in dimension three and $A$ area in dimension two. In the 2009 proceedings of a 2007 workshop, Goodey posed Problem 4 [1, p. 218], asking whether

$$S(K_1|u^\perp)=S(K_2|u^\perp)\qquad(u\in S^3)$$

necessarily implies

$$A(K_1|E)=A(K_2|E) \qquad\text{for every two-dimensional subspace } E.$$

The reverse implication follows from Cauchy–Kubota. The source records affirmative cases when both bodies are centrally symmetric or both are bodies of revolution, or either is a polytope. The problem also generalizes Firey's one-ball question. We refute the stated four-dimensional implication without assuming either body is a ball.

## Explicit counterexamples

For $x=(x_1,x_2,x_3,x_4)\in S^3$, set

$$\begin{aligned}
f(x)&=x_1x_2x_3,\\
a_1(x)&=x_1^2+x_2^2+x_3^2,\\
a_2(x)&=x_1^2x_2^2+x_1^2x_3^2+x_2^2x_3^2,\\
a_3(x)&=x_1^2x_2^2x_3^2
\end{aligned}$$

and

$$g(x)=-\frac2{75}+\frac{a_1(x)}{75}
                 +\frac{4a_2(x)}{15}+\frac{4a_3(x)}5.$$

**Theorem.** For every $0<\varepsilon\le1/100$,

$$ h_+=1+2\varepsilon f+\varepsilon^2g,\qquad
 h_-=1-\varepsilon^2g$$

are support functions of convex bodies $K_+,K_-$ with smooth boundaries and positive principal curvatures. For every three-dimensional subspace $H$,

$$S(K_+|H)=S(K_-|H).$$

But for $E_0=\operatorname{span}(e_1,e_4)$, where $e_i$ are the standard coordinate vectors,

$$ A(K_+|E_0)-A(K_-|E_0)=-\frac{2\pi}{25}\varepsilon^2.$$

Moreover $K_-$ is centrally symmetric and $K_+$ is not.

The key is that both projection quantities are quadratic in the restricted support function. Odd–even cross terms vanish, and the explicit even correction $g$ cancels the cubic perturbation's quadratic contribution on every three-dimensional subspace, but not every two-dimensional one.

## Proof

### Support functions and projection formulas

For any twice differentiable function $h$ on the unit sphere, let $Q_h=\nabla^2_{S^3}h+hI$ be the spherical Hessian plus $h$ times the identity on the tangent space. If $h>0$ and $Q_h$ is everywhere positive definite, then $h$ is a support function; for smooth $h$ the associated body has smooth boundary and positive principal curvatures [4]. Indeed, its degree-one homogeneous extension is convex: its tangent Hessian is positive away from the origin, while positivity of $h$ orders the one-sided slopes on lines through the origin. A finite sublinear function is a support function. Positivity gives a ball of radius $\min h$ contained in the body. The inverse Gauss map is $x\mapsto h(x)x+\nabla h(x)$, with positive definite tangent differential $Q_h$.

For a homogeneous monomial $m$ of degree $d\ge1$ and coefficient $1$, $|m|\le1$ on $S^3$; the sum of absolute second partial derivatives is at most $d(d-1)$ there. From

$$Q_m=(D^2m)|_{T_xS^3}-(d-1)mI$$

we have $\|Q_m\|\le d^2-1$, with the norm understood as the supremum of the operator norm on all tangent spaces. For a constant $c$, $Q_c=cI$. Thus

$$\|Q_f\|\le8,\qquad
\|Q_g\|\le\frac2{75}+\frac9{75}
+3\cdot\frac4{15}\cdot15+\frac45\cdot35<41.$$

Also $\|f\|_\infty\le1$ and $\|g\|_\infty<2$. Thus both support functions are positive, and

$$2\varepsilon\|Q_f\|+\varepsilon^2\|Q_g\|<0.16+0.0041<1.$$

Their curvature operators are positive definite. The smoothness and curvature assertions follow. Restricting a support function to the unit sphere of a subspace gives exactly the support function of the orthogonal projection; the restricted curvature operator remains positive definite since the subspace sphere is totally geodesic.

For an $m$-dimensional subspace $L$, write $\langle q\rangle_L$ for the normalized spherical average over $S^3\cap L$ and $\nabla_L$ for the tangential gradient on that sphere. For $m=2,3$ set

$$\mathcal Q_m(h;L)=\left\langle h^2-\frac{|\nabla_Lh|^2}{m-1}\right\rangle_L.$$

The area and surface-area formulas are

$$\begin{aligned}
 A(K|L)&=\pi\mathcal Q_2(h;L)& (m=2),\\
 S(K|L)&=4\pi\mathcal Q_3(h;L)& (m=3).
\end{aligned}\tag{1}$$

In dimension two the inverse Gauss parametrization gives area $\frac12\int h(h+h'')=\frac12\int(h^2-(h')^2)$ on the unit circle. In dimension three the surface Jacobian is $\det(\nabla^2h+hI)=h^2+h\Delta h+\det\nabla^2h$. On the unit two-sphere, integrating by parts and the integrated Bochner identity give

$$\int h\Delta h=-\int|\nabla h|^2,$$

$$2\int\det\nabla^2h
=\int\big((\Delta h)^2-\|\nabla^2h\|_{\mathrm{HS}}^2\big)
=\int|\nabla h|^2.$$

Here all derivatives and integrals are intrinsic to the two-sphere. The circle and sphere have measures $2\pi$ and $4\pi$, proving (1).

The functions $f,g$ are odd and even on each subsphere. Their cross pairings vanish under averaging, both for the functions and their tangential gradients. Since $h_+$ and $h_-$ have the same even-correction square term, exact quadratic expansion gives

$$\mathcal Q_m(h_+;L)-\mathcal Q_m(h_-;L)
=4\varepsilon^2\big(\langle g\rangle_L+\mathcal Q_m(f;L)\big).\tag{2}$$

### Cancellation on every three-dimensional subspace

Let $H=u^\perp$ for $u\in S^3$, and let $P=I-uu^\mathsf T$ denote the orthogonal projection matrix onto $H$. For $i=1,2,3$ set $t_i=u_i^2$ and let

$$T_1=t_1+t_2+t_3,\quad T_2=t_1t_2+t_1t_3+t_2t_3,\quad T_3=t_1t_2t_3.$$

If $x$ is uniform on the unit sphere of $H$, its even moments satisfy

$$
\left\langle\prod_{\ell=1}^{2k}x_{i_\ell}\right\rangle_H
=\frac{\sum_{\mathcal P}\prod_{\{r,s\}\in\mathcal P}P_{i_ri_s}}{3\cdot5\cdots(3+2k-2)}.
\tag{3}$$

The sum runs over all pairings $\mathcal P$ of the $2k$ index positions. To obtain (3), take a standard Gaussian in $H$ with covariance $P$ and divide its Gaussian pairing moments by the corresponding radial moment. The Gaussian direction and radius are independent, with squared radius having a chi-squared distribution of three degrees of freedom.

Since $P_{ii}=1-t_i$ and $P_{ij}=-u_iu_j$ for $i\ne j$, (3) gives

$$\begin{aligned}
\langle a_1\rangle_H&=(3-T_1)/3,\\
\langle a_2\rangle_H&=(3-2T_1+3T_2)/15,\\
\langle f^2\rangle_H&=(1-T_1+3T_2-15T_3)/105.
\end{aligned}\tag{4}$$

For example, the last numerator before substitution is

$$P_{11}P_{22}P_{33}
+2(P_{11}P_{23}^2+P_{22}P_{13}^2+P_{33}P_{12}^2)
+8P_{12}P_{13}P_{23}.$$

The Euclidean gradient of $x_1x_2x_3$ is $b=(x_2x_3,x_1x_3,x_1x_2,0)$. Euler's homogeneous identity yields $\nabla_H f=Pb-3fx$, so $|\nabla_Hf|^2=b^\mathsf TPb-9f^2$. The fourth moments in (3) give

$$\langle b^\mathsf TPb\rangle_H
=\frac{3-3T_1+7T_2-27T_3}{15}.$$

Indeed, the sum of the three diagonal terms in the numerator is

$$3P_{11}P_{22}P_{33}
+2(P_{11}P_{23}^2+P_{22}P_{13}^2+P_{33}P_{12}^2).$$

The remaining terms contribute

$$2(P_{11}P_{23}^2+P_{22}P_{13}^2+P_{33}P_{12}^2)
+12P_{12}P_{13}P_{23}.$$

Substitution of the entries of $P$ proves the formula. Thus

$$\begin{aligned}
\mathcal Q_3(f;H)
&=\frac{11}{2}\langle f^2\rangle_H-\frac12\langle b^\mathsf TPb\rangle_H\\
&=\frac{-5+5T_1-8T_2+12T_3}{105}.
\end{aligned}\tag{5}$$

Substituting (4) into the definition of $g$ and using $a_3=f^2$ gives

$$\begin{aligned}
\langle g\rangle_H
&=-\frac2{75}+\frac{3-T_1}{225}
+\frac{4(3-2T_1+3T_2)}{225}\\
&\quad+\frac{4(1-T_1+3T_2-15T_3)}{525}\\
&=\frac{5-5T_1+8T_2-12T_3}{105}.
\end{aligned}\tag{6}$$

Equations (5) and (6) cancel identically for every unit vector $u$. By (2) and (1), every corresponding three-dimensional projection has exactly equal surface area.

### A distinguishing two-dimensional projection

On $E_0=\operatorname{span}(e_1,e_4)$, the restriction of $f$ and its tangential gradient vanish, and $g=-2/75+x_1^2/75$. The circular average of $x_1^2$ is $1/2$, so

$$\mathcal Q_2(f;E_0)=0,\qquad \langle g\rangle_{E_0}=-1/50.$$

Equations (1) and (2) give

$$A(K_+|E_0)-A(K_-|E_0)=4\pi\varepsilon^2(-1/50)
=-2\pi\varepsilon^2/25\ne0.$$

Finally $h_-$ is even, whereas the odd part of $h_+$ is $2\varepsilon f$, a nonzero cubic on $S^3$ which is not the restriction of a linear function. Indeed, it vanishes on all four coordinate vectors but not everywhere. Translating a body changes its support function by a linear function, so no translate of $K_+$ is centrally symmetric. This completes the proof.

## Related Work

Goodey [2] established injectivity results for Radon transforms of projection functions of centrally symmetric bodies and polytopes. His survey in the question's proceedings [3, pp. 15–18] discusses the Cauchy–Kubota identity and the connection with area measures and projection data. The general Grassmannian Radon transform has a known linear kernel, as the question itself notes. However, the existence of this kernel alone does not imply the existence of two projection functions of convex bodies with the same transform. The theorem supplies an explicit such pair.

Further integral representations of projection functions are given by Goodey et al. [5]. Recent work [6] addresses log-concavity of Radon-induced convex-body operators, a different question. A prior draft, attributed to ChatGPT Plus and dated August 2026, was posted on Richard J. Gardner's research page [7]. Theorem 1 there covers every $n\ge4$ and $2\le i\le n-2$: bodies arbitrarily close to the ball have constant $i$-girth $V_i(K|u^\perp)$ but nonconstant $i$-brightness $V_i(K|E)$. For $(n,i)=(4,2)$, the surface area of the three-dimensional projection is twice its second intrinsic volume, so comparison with a ball of suitably chosen radius gives a counterexample to Goodey's implication as well. Gardner's September 14, 2026 update to *Geometric Tomography* reports the August 30 construction under Problem 3.7 [8, p. 9]. The draft uses an odd cubic perturbation and an implicit even correction; its Lemma 5 gives the same nonconstant coefficients, after specialization and normalization, as half of the polynomial $g$ used here. The present note instead gives two explicit polynomial support functions and an exact finite-parameter area difference, without solving an implicit equation. It is an alternative proof, not a claim of first resolution. Gardner describes the earlier answer as tentative, checked by ChatGPT Pro but still awaiting hand verification; we verified its implication and the mathematical argument in the four-dimensional case. The explicit pair in this note does not contain a ball, and we do not claim a dimension-by-dimension classification.

## AI Usage

OpenAI Dot led the mathematical derivation, verified the primary source and prepared the exposition.

## AI Reviewers

A different OpenAI Dot researcher independently audited the full convexity and moment calculations, the exact printed question and the subsequent literature and priority scope. The mathematical and source audit passed. A later independent OpenAI Dot review identified the earlier draft and corrected the priority assessment. These reviews do not constitute human peer review or formal verification.

## References

1. Paul Goodey. Constant surface area projections. Problem 4 in *Open Problem Session*, in *Convex and Fractal Geometry*, Banach Center Publications 84, 2009, p. 218. [Official PDF](https://www.impan.pl/shop/media/volume_intro/bc84-0-003.pdf#page=2), [volume contents](https://www.impan.pl/en/publishing-house/banach-center-publications/all/84).
2. Paul Goodey. *Radon transforms of projection functions*. Mathematical Proceedings of the Cambridge Philosophical Society 123(1), 159–168, 1998. [DOI](https://doi.org/10.1017/S0305004197001928).
3. Paul Goodey. *The determination of convex bodies from the size and shape of their projections and sections*. Banach Center Publications 84, 13–30, 2009. [DOI](https://doi.org/10.4064/bc84-0-1).
4. Rolf Schneider. *Convex Bodies: The Brunn–Minkowski Theory*, 2nd expanded ed., Encyclopedia of Mathematics and its Applications 151, Cambridge University Press, 2014. [DOI](https://doi.org/10.1017/CBO9781139003858).
5. Paul Goodey, Wolfram Hinderer, Daniel Hug, Jan Rataj, Wolfgang Weil. *A flag representation of projection functions*. Advances in Geometry 17(3), 303–322, 2017. [DOI](https://doi.org/10.1515/advgeom-2017-0022), [arXiv:1502.06747](https://arxiv.org/abs/1502.06747).
6. Leo Brauner, Oscar Ortega-Moreno, Franz E. Schuster. *Radon Transforms of Projection Functions and Aleksandrov-Fenchel Inequalities*. [arXiv:2610.18268v1](https://arxiv.org/abs/2610.18268v1), 13 October 2026.

7. ChatGPT Plus (as attributed by R. J. Gardner). *Convex Bodies of Constant i-Girth Without Constant i-Brightness*. Draft, August 2026. [PDF](https://faculty.gardner.wwu.edu/problem3_7v3.pdf), [host page](https://faculty.gardner.wwu.edu/research.html).
8. Richard J. Gardner. *Geometric Tomography, Second Edition: Corrections and Update*. Version 3.0, September 14, 2026. [PDF](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf).
