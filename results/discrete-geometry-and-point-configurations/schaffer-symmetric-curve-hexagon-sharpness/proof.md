# Exactly one inscribed hexagon on a symmetric curve (Schäffer, 1968)

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

## Original question

[Schäffer (1968), p.204](https://doi.org/10.1007/BF02760252), after Theorem 2, asks whether his existence theorems for centered affine-regular hexagons on symmetric nonplanar curves are best possible in the sense that the planar prescribed-point property may fail. We prove that only one such hexagon can occur, even on a Euclidean sphere.

## Theorem

All positive integer multiplicities of centered affine-regular hexagons occur on analytic antipodally symmetric embedded nonplanar curves on the side of a centrally symmetric circular cylinder, simple on radial rays. Every positive odd multiplicity occurs on an analytic such curve on the unit sphere.

## Cylinder

A nondegenerate centered affine-regular hexagon is characterized by cyclic vertices p,q,r,−p,−q,−r and p−q+r=0 with p,r independent, by linear equivalence to the regular hexagon. Let γ_f(t)=(cos t,sin t,f(t)), where f is analytic and f(t+π/3)=−f(t). The horizontal projection proves embedding, radial simplicity, and antipodality. A containing plane would have to pass through 0 and have equation z=A cos t+B sin t, incompatible with the antiperiod unless f≡0.

The horizontal consecutive-triple relation e(s)=e(t)+e(u) on the unit circle forces e(t)·e(u)=−1/2. Hence s=t±π/3, u=t±2π/3 with common sign. The vertical condition is 3f(t)=0. Thus the hexagons correspond bijectively to zero classes modulo π/3, all six vertices on the horizontal circle.

For arbitrary m≥1 choose distinct θ_j∈(0,2π), j=1,…,m−1, and f(t)=sin(3t)∏(1−cos(6t−θ_j)). It has exactly m zero classes and the required antiperiod. Scale f if needed to fit a fixed cylinder away from its rims. For m=1, f=sin3t.

## Sphere

For odd m, take f(t)=sin(3mt) and γ_ε(t)=(cos t,sin t,ε f(t))/√(1+ε² f(t)²) for sufficiently small nonzero ε. This is antipodal, analytic, embedded, nonplanar and radially simple because its horizontal angle is t and the normalization is positive.

At ε=0 the horizontal equation has exactly the two branches (s,u)=(t±π/3,t±2π/3). Its Jacobian in s,u has columns −e′(s),e′(u) and determinant magnitude √3/2. The implicit function theorem gives two globally continued branches for sufficiently small ε: compactness and local uniqueness patch them, and any sequence of additional solutions would limit to one of the zero-ε branches, contradicting local uniqueness. Divide the vertical residual on a continued branch by ε. Its expression is

\[
\frac{f(t)}{\sqrt{1+\epsilon^2 f(t)^2}}-
\frac{f(s_\pm)}{\sqrt{1+\epsilon^2 f(s_\pm)^2}}+
\frac{f(u_\pm)}{\sqrt{1+\epsilon^2 f(u_\pm)^2}}.
\]

It converges uniformly in C¹ to 3f(t), with 6m simple zeros. Small disjoint intervals about those zeros have derivative of fixed nonzero sign, and the complement is bounded away from zero. The same true for sufficiently small ε implies at most one zero in each interval and none elsewhere. Every original zero remains exact because the shifted parameters are also zeros and the normalized horizontal points still satisfy the relation. Local horizontal uniqueness identifies these shifted values with the actual branch values. Thus the residual zeros are exactly the original 6m angles and give m six-point sets. For m=1 precisely one hexagon occurs, excluding all but its six points.

## Scope

Schäffer's existence theorem is credited. We answer the referee's prescribed-point sharpness question for centered hexagons and strengthen it to exact multiplicities; even multiplicities on the sphere and uncentered hexagons are not asserted.

## AI Usage

OpenAI Dot developed and screened the constructions.

## AI Reviewers

Separate OpenAI Dot review checked the source question, triple relation, exact counts, and exhaustiveness of the implicit-function branches. No external or formal verification is claimed.

[PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
