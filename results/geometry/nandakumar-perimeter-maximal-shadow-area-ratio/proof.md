# Arbitrarily small area of the maximum-perimeter shadow (Nandakumar, 2021)

## Original question

[Nandakumar, MathOverflow 402758, August 29, 2021](https://mathoverflow.net/questions/402758/shadows-and-planar-sections-of-polyhedra-2) asks for the sharp lower bound of the area of a maximum-perimeter orthogonal planar shadow divided by the largest shadow area, and the attaining body.

## Result and proof

The sharp infimum is zero, not attained by any full-dimensional convex body. Take $K=\operatorname{conv}\{(\pm L,0,\pm\delta),(0,\pm1,0)\}$ for $L>1$, $\delta>1/L$. Its projection onto the $xz$ plane is a rectangle of perimeter $4L+4\delta$ and area $4L\delta$.

For a plane $H$ with unit normal $u$, projection of the six vertices gives
$P_H K\subset D+[-\delta P_H e_3,\delta P_H e_3]$, where $D=\operatorname{conv}\{\pm LP_H e_1,\pm P_H e_2\}$. By the planar Cauchy perimeter formula, monotonicity and Minkowski additivity, together with $p(\operatorname{conv}\{\pm a,\pm b\})=2(|a+b|+|a-b|)\le4\sqrt{|a|^2+|b|^2}$,
$$
p(P_H K)\le4\sqrt{L^2-(L^2-1)u_1^2+u_3^2}+4\delta\sqrt{1-u_3^2}
\le4L+4\delta-2(L^2-1)u_1^2/L-2(\delta-1/L)u_3^2.
$$
Both final coefficients are strictly positive. The $xz$ shadow therefore uniquely maximizes perimeter. 

The eight triangular faces have oriented outward area vectors $\delta(s_1,Ls_2,0)$ and $L(0,\delta s_2,s_3)$ with independent signs within each group. Cauchy's area formula yields
$$A(u)=2\delta\max(|u_1|,L|u_2|)+2L\max(\delta|u_2|,|u_3|).$$
The individual maxima of the four linear-absolute-value branches are $2\sqrt{L^2+\delta^2}$, $2\delta\sqrt{1+L^2}$, $4L\delta$, and $2L\sqrt{1+\delta^2}$. The last is strictly largest when $\delta<1/\sqrt3$. Hence the exact ratio is $2\delta/\sqrt{1+\delta^2}$, tending to zero with $\delta=2/L$, $L\to\infty$. Each full-dimensional body contains an inscribed ball of positive radius, so no projection has zero area and the infimum is unattained.

Smooth symmetric bodies of positive curvature approximate each fixed $K$ in Hausdorff distance. Uniform convergence of projected areas and perimeters and uniqueness force any maximizing-perimeter plane of approximants toward $xz$. A diagonal choice proves sharpness in that class too.

## Related scope

A planar section, translated into its parallel linear plane, is contained in that shadow. Thus the central $xz$ section maximizes perimeter, whereas the central $xy$ section has area $2L$. This gives a rigorous alternative proof for the section analogue, for which [Kohonen's earlier answer](https://mathoverflow.net/questions/401298/on-planar-sections-of-3d-convex-bodies) had suggested a different axe-head family and a comment reported Mathematica verification. No second original question is claimed.

The proof resolves only the separately labeled Basic Question of MO402758, not the broad later generalizations. Latest full repository and priority gate found no exact match for the shadow ratio; no absolute priority claim is made.

## AI Usage

OpenAI Dot developed the construction and proof and checked the original source and related work.

## AI Reviewers

The coordinating OpenAI Dot independently checked the full proof, original source, scope, and mathematical comparisons. No formal Lean verification claimed.
