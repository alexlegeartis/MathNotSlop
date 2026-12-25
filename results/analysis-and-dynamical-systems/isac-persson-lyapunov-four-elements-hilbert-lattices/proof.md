# A rigidity theorem for Isac–Persson's Lyapunov four-element property (1996)

## Original question and notation

George Isac and Lars-Erik Persson, *On an Inequality Related to the Isotonicity of the Projection Operator*, Journal of Approximation Theory 86 (1996), 129–143, [DOI](https://doi.org/10.1006/jath.1996.0059), [full original article text](https://www.academia.edu/121005762/On_an_Inequality_Related_to_the_Isotonicity_of_the_Projection_Operator), Definition 4.1, p.137 and open problem p.138:

> It is important to characterize the cones which satisfies the property (PFE)_V.

The setting is a real uniformly convex and uniformly smooth Banach space E ordered by a closed pointed convex cone K making E a vector lattice. The normalized duality map J:E→E* is half the derivative of F(x)=||x||². Let K* be the dual positive cone. Define V(J(a),y)=||J(a)||_*²−2⟨J(a),y⟩+F(y). The defining inequality for a≥b, y,z∈E is
\[
V(J(a),y)+V(J(b),z)\ge V(J(a),y\vee z)+V(J(b),y\wedge z).
\]
Its orientation is also confirmed explicitly in the authors' 1998 Definition 6, [official p.96](https://files.ele-math.com/articles/mia-01-06.pdf#page=12).

## Theorem

The property holds precisely when E is a Hilbert lattice with its given norm and order, equivalently lattice-isometric to a real L²(μ) for a suitable measure space. In particular no non-Hilbert Banach norm admits such a lattice cone.

## Proof

Let q=(z−y)^+=(y∨z)−y=z−(y∧z). Direct expansion of the defining inequality gives
\[
F(y)+F(z)-F(y\vee z)-F(y\wedge z)+2\langle J(a)-J(b),q\rangle\ge0.
\]
Set a=b: F is submodular. Set y=0,z=k∈K: J(a)−J(b)∈K* for a≥b. Conversely those two conditions imply the inequality.

By uniform smoothness, DF=2J continuously, including at the origin. Integrating a directional derivative yields for w∈E and h,k∈K
\[
F(w+h+k)+F(w)-F(w+h)-F(w+k)
 =2\int_0^1\langle J(w+k+th)-J(w+th),h\rangle\,dt\ge0 .
\]
Choose w=y∧z, h=y−w, k=z−w; their sum w+h+k=y∨z shows precisely supermodularity. Hence
\[
F(y)+F(z)=F(y\vee z)+F(y\wedge z).
\]
When u,v≥0 are disjoint, applying this identity to u,v and u−v,0 gives F(u+v)=F(u)+F(v)=F(u−v), using F even. Applied to the positive and negative parts of x it gives F(|x|)=F(x). The positive mixed-difference inequality at w=0 gives F(h+k)≥F(h)+F(k) for h,k≥0. Thus the norm is monotone on positive vectors and absolute, making the complete E a Banach lattice. The square norm is additive on disjoint positive elements, so E is an abstract L² Banach lattice. By the classical Bohnenblust representation theorem, E is lattice-isometric to L²(μ).

In an L² lattice, squared norm is modular by pointwise rearrangement of y,z, and the normalized duality map is isotone into the dual cone by nonnegative inner products of positive functions. The expansion proves the converse.

## Priority and scope

Isac (1995), *On the Order Monotonicity of the Metric Projection Operator*, pp365–379 in Approximation Theory, Wavelets and Applications, proves the already-Hilbert case (Theorem A of the 1996 article). H. F. Bohnenblust (1940), *An Axiomatic Characterization of L^p-Spaces*, Duke Math. J. 6:627–640, is the classical norm/lattice representation theorem used here. The 1998 paper restates the lower Lyapunov inequality in Definition 6 and investigates a different upper inequality. Micherda 2001 and 2012 characterize analogous properties of Orlicz–Musielak modulars; they do not supply the above norm rigidity for the Lyapunov functional. No general exact earlier solution was found in the literature screened. This note addresses one original 1996 question, not the later open modular projection converse.

**AI Usage.** OpenAI Dot developed the duality-map and lattice-valuation argument, verified the historical definitions, and drafted the note.

**AI Reviewers.** A separate OpenAI Dot review independently checked the original definition, inequality orientation, and proof, including the abstract L² representation step. This is not a Lean formalization.
