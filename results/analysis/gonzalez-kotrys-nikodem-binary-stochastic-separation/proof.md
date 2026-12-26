# The sharp number of tests for convex stochastic separation

**Original question (2016).** [González–Kotrys–Nikodem, Remark 2, p.368](https://publi.math.unideb.hu/paper/2110/download/10_5486_PMD_2016_7493.pdf#page=4) asks whether their stochastic separation theorem on an interval only needs the condition for two points rather than arbitrary finite convex combinations.

**Answer.** Yes. More generally, in dimension \(d\), \(d+1\) points suffice and are necessary.

For fixed deterministic points \(t_i\) and coefficients \(\lambda_i\), set \(t=\sum_i\lambda_it_i\). The compact polytope
\[
P=\{a_i\ge0:\sum_i a_i=1,\ \sum_i a_it_i=t\}
\]
has extreme points with at most \(d+1\) positive coordinates: if more coordinates are positive, a linear dependence among their augmented vectors \((1,t_i)\) permits a two-sided perturbation. Decompose \(\lambda\) as a finite convex combination of these extreme points. Each resulting deterministic representation satisfies the hypothesized almost-sure inequality. Intersect the finitely many events and combine the inequalities to obtain
\[
X(t)\le\sum_i\lambda_iY(t_i)\quad\text{a.s.}
\]
for the original arbitrary tuple. This is exactly the source's Theorem 1 hypothesis for \(d=1\).

In arbitrary finite dimension set \(Z(t)\) equal to the essential infimum of \(\sum_i a_iY(t_i)\) over deterministic finite representations of \(t\). This is measurable and satisfies \(X(t)\le Z(t)\le Y(t)\) a.s. Combining representations at two points and taking essential infima successively proves stochastic convexity. Conversely a convex separator implies all tests by finite Jensen iteration.

For sharpness take the standard \(d\)-simplex and \(X(t)=\prod_{j=0}^d t_j\), \(Y(t)=1-\sum_{j=0}^d t_j^2\) in barycentric coordinates. In any mixture of at most \(d\) points \(u^i\), choose at each one a maximizing coordinate. An index \(\ell\) is absent from the choices; hence \(Y(u^i)\ge1-\max_j u_j^i\ge u_\ell^i\). At the resulting barycenter, \(\sum_i\lambda_iY(u^i)\ge t_\ell\ge X(t)\). But the barycenter of all \(d+1\) vertices has \(X(t)>0\) while every vertex has \(Y=0\). Thus no separator exists. The quadratic shift also gives the sharp strong-convex version.
