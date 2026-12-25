# Luo–Pak (2009), OWR Problem 12: mixed length/dihedral infinitesimal rigidity fails even for a tetrahedron

## Original question

> Is a simplicial convex 3-polytope infinitesimally rigid when either the length or dihedral angle is fixed at every edge, with at least one length fixed? (Paraphrase, OWR 2009, Problem 12.)

Exact original printed p110 in Open Problems in Discrete Differential Geometry, OWR 02/2009, https://ems.press/content/serial-article-files/46203#page=36 and author extract https://page.mi.fu-berlin.de/rote/Kram/OWR-DDG09-problems.pdf#page=4 . Problem 12 (Feng Luo and Igor Pak) asks if a simplicial convex 3-polytope is infinitesimally rigid with one of its length or dihedral angle fixed at every edge and at least one length specified (paraphrase). The report notes that global rigidity is already known to fail, so only first-order counterexample is claimed as new original-question resolution. 

## Explicit tetrahedron
Take A=(1,0,2), B=(1,1,2), C=(0,0,0), D=(0,0,1). The determinant of the three vectors B−A,C−A,D−A is 1, so a nondegenerate tetrahedron. Fix lengths of AC, AD, BC, BD, CD, and dihedral angle at AB. Let A,C,D be stationary and B(t)=(cos t−sin t, sin t+cos t, 2), rotating about CD. All five specified lengths remain exactly fixed. B'(0)=(-1,1,0), and derivative of |B−A| at zero equals 1, hence motion is not infinitesimally rigid.

Let e(t)=B(t)−A, n_C(t)=e(t)×(C−A), n_D(t)=e(t)×(D−A). At zero:
 n_C=(-2,0,1), n_D=(-1,0,1),
 n_C'=(-2,-2,1)=n_C+(0,-2,0),
 n_D'=(-1,-1,1)=n_D+(0,-1,0).
Derivative of a nonzero vector's normalized direction is its derivative's component perpendicular to itself, divided by its norm. Thus both unit normal derivatives at zero are in the y direction, orthogonal to both original normals in the xz plane. The derivative of the dot product of the two unit normals is zero. Its value lies strictly between −1 and 1 because the tetrahedron is nondegenerate. The internal dihedral angle at AB is the angle between the normals when both are formed with the same directed AB edge (rotate the two rays of the cross-section perpendicular to AB by the same rotation), or alternatively the complementary angle for an opposite outward convention; either way its derivative is zero. This fixes the sixth specified quantity to first order. The velocity is nontrivial as |AB|'=1. It is not a continuous mixed flex, nor does the original infinitesimal question require one.

## General mechanism, optional
For 0<a<b, 0<c<h, choose C=(0,0,0), D=(0,0,c), A=(a,0,h), B(θ)=(b cosθ,b sinθ,h), 0<θ<π. The five edge lengths other than AB are fixed; the volume is abc sinθ/6>0. The distance from the origin to the horizontal line through A,B is s(θ)=ab sinθ / sqrt(a²+b²−2ab cosθ). It is positive on (0,π), vanishes at both endpoints, and peaks at s=a when cosθ=a/b (line tangent to the circle of radius a at A). The angle at AB is arctan(h/s)−arctan((h−c)/s), a smooth function of s>0; it is positive and tends to zero as s→0. Therefore some interior θ makes its derivative zero (indeed at the maximum of s), whereas |AB|'=ab sinθ/|AB|>0 throughout. The integer example is a=1,b=√2,c=1,h=2 and θ=π/4. Moreover, the endpoint-angle-zero mechanism survives all small independent perturbations of the five fixed lengths: hold C,D on the z-axis with their new distance c, use A=(a,0,h_A), B=(b cosθ,b sinθ,h_B). Their positive radii and heights are continuous functions of the distances to C,D by elementary subtraction of squared distances. At θ=0,π the coplanar C,D remain strictly on the same side of AB for sufficiently small parameter perturbations (strict sidedness at the displayed example because h>c and a<b). In the cross section, the limits of the dihedral angle are zero at both endpoints. On (0,π) the tetrahedron is nondegenerate, its angle positive and |AB| strictly increasing, so the interior maximum is another nontrivial infinitesimal mixed flex. Thus the obstruction occurs for an open neighborhood of five-length data, not merely a special choice of those data. This does not claim generic mixed nonrigidity in full tetrahedron realization space.

## Related Work
Exact primary 2009 question and global-prior statement above. Pak's author book Lectures on Discrete and Polyhedral Geometry (2010), §33 Exercise 33.9(b,c), https://www.math.ucla.edu/~pak/geompol8.pdf , asks for examples of global ambiguity with THREE lengths at a common vertex and three opposite dihedral angles, and for proof of absence of continuous flex with exactly that pattern. Neither directly gives the 5-length infinitesimal counterexample. Exercise 28.8 proves off-diagonal derivative symmetry associated with Schläfli identity. Classical all-length and all-angle rigidity are not contradicted. Searches for exact original wording, Luo/Pak mixed dihedral rigidity, five-edge-length stationarity, EulerSolve, MathDB and other new sources returned no exact proof; official full LTS 89259 rows found only arxiv-2307.14769 (nonconvex polyhedra with all edge lengths and dihedral angles, different; outcome open, not equivalent). Actual full MathNotSlop main README cached 52816b87ea3d21d22e2e15b7f40b969e4d365567 had no exact match. Do not claim absolute priority or count the already-known global ambiguity as an additional result.

## AI Usage

Research led by OpenAI Dot, which developed the proof and exposition.

## AI Reviewers

Independent OpenAI Dot mathematical and source review passed on 25 December 2026. No human peer review or Lean formalization is claimed.

