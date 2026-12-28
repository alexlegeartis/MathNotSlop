# Uniform piercing of finite-direction polytopes (1998)

## Problem and scope

Frank Nielsen asks in [*On Point Covers of c-Oriented Polygons*, CCCG 1998, §3.2.3, p. 7](https://www.cccg.ca/proceedings/1998/cccg98-nielsen-point.ps.gz) “whether \(\mathcal G(2,c)\) is bounded or not (assuming \(c\) as a constant parameter) for arbitrary infinitely many \(c\)-oriented polytopes.” The [2001 journal version, §3.2.3, p. 26](https://www.lix.polytechnique.fr/~nielsen/PiercingBoxes/2001-J-TCS-PiercingOrientedPolygons.pdf#page=10) repeats the question. Both original pages were directly inspected. The family has a common set of \(c\) allowed one-sided facet directions. A piercing set meets each member. The question is whether a common finite upper bound on the size of such a set exists for all pairwise intersecting families, including infinite families. It is not a request for the sharp dependence on \(c\). Section 3.2 of the journal article is in arbitrary dimension.

## Theorem

Fix nonzero \(a_1,\ldots,a_c\in\mathbb R^d\), where \(d\ge1\) and \(c\ge2\). Let \(\mathcal P\) be any pairwise intersecting family of nonempty compact polytopes

\[
P_i=\{x:a_j\cdot x\le b_{ij},\quad 1\le j\le c\}.
\]

Then \(\mathcal P\) can be pierced by at most

\[
M(c)=\left((4c^2+1)^{c-1}\right)^{2^c}
\]

points. This is uniform in \(d\), the common normals and the cardinality of \(\mathcal P\). Missing inequalities in a representation may be added redundantly using the polytope's finite supporting values. In positive dimension the case \(c=1\) is vacuous.

### Lemma: a finite grid for simplices

Let \(r\ge2\) and \(H=\{y\in\mathbb R^r:\sum_j y_j=0\}\). An arbitrary finite pairwise intersecting family of nonempty simplices

\[
 S_i=\{y\in H:y_j\le h_{ij},\ 1\le j\le r\},
 \qquad h_i\in\mathbb R^r,
\]

is pierced by at most \(N(r)=(4r^2+1)^{r-1}\) points.

**Proof.** Set \(R_i=\sum_j h_{ij}\). For every \(y\in S_i\), the slacks \(h_{ij}-y_j\) are nonnegative and sum to \(R_i\). Choose \(S_0\) minimizing \(R_i\). If \(R_0=0\), it is a singleton, whose point must belong to every \(S_i\). Otherwise apply a common dilation to make \(R_0=1\). Now all \(R_i\ge1\).

Pick \(y_i\in S_i\cap S_0\). Since its slacks in \(S_0\) sum to \(1\), \(\|y_i-h_0\|_\infty\le1\). The center \(u_i=h_i-(R_i/r)\mathbf 1\in H\) has every slack \(R_i/r\). Set

\[
 z_i=(1-1/R_i)y_i+u_i/R_i.
\]

Every coordinate slack of \(z_i\) in \(S_i\) is at least \(1/r\). Also \(y_i,u_i\in S_i\), so their slacks belong to \([0,R_i]\); consequently

\[
 \|z_i-y_i\|_\infty\le1,\qquad
 \|z_i-h_0\|_\infty\le2.
\]

Use a fixed grid in \(H\) whose first \(r-1\) coordinates are \(h_{0j}+k_j/r^2\) with integer \(k_j\in[-2r^2,2r^2]\), and whose last coordinate is minus the sum of the others. It has \(N(r)\) points. Rounding the first \(r-1\) coordinates of \(z_i\) gives errors at most \(1/(2r^2)\); the last error is at most \((r-1)/(2r^2)\). Each is strictly less than \(1/r\), so the rounded point remains in \(S_i\). The one grid therefore pierces every \(S_i\). Undo the common dilation.

### Finite families: positive dependencies

Write \(A\) for the matrix of rows \(a_j^\mathsf T\), and define the cone

\[
 C=\{\lambda\ge0:A^\mathsf T\lambda=0\}.
\]

Let \(\Lambda\) be the vertices of the compact section \(D=\{\lambda\in C:\sum_j\lambda_j=1\}\), taking \(\Lambda=\varnothing\) if \(C=\{0\}\). Normalizing a nonzero element of \(C\) and expressing it as a convex combination of vertices of \(D\) shows that the elements of \(\Lambda\) generate \(C\) by nonnegative linear combinations.

For \(\lambda\in\Lambda\), let \(I_\lambda=\{j:\lambda_j>0\}\) and \(r_\lambda=|I_\lambda|\). The vectors \((a_j,1)\), \(j\in I_\lambda\), are linearly independent: a nonzero dependence allows small opposite perturbations of the positive entries of \(\lambda\), preserving the zero entries, \(A^\mathsf T\lambda=0\) and coordinate sum \(1\). This contradicts extremality. Therefore \(r_\lambda\le\min(c,d+1)\), and a vertex is uniquely determined by its support. Since \(a_j\ne0\), \(r_\lambda\ge2\). There are at most \(2^c\) vertices.

For each \(\lambda\in\Lambda\) take the hyperplane

\[
 H_\lambda=\{y\in\mathbb R^{I_\lambda}:\sum_{j\in I_\lambda}y_j=0\}
\]

and the simplex family

\[
 S_i^\lambda=\{y\in H_\lambda:y_j\le\lambda_j b_{ij},\ j\in I_\lambda\}.
\]

For \(x\in P_i\), the coordinates \(y_j=\lambda_j a_j\cdot x\) define a point of \(S_i^\lambda\); the zero-sum identity follows from \(A^\mathsf T\lambda=0\). If \(x\in P_i\cap P_k\), the same point belongs to \(S_i^\lambda\cap S_k^\lambda\). Thus the family consists of pairwise intersecting nonempty simplices, allowing singletons. No surjectivity of the map is required.

For every \(\lambda\), choose a list of at most \(N(r_\lambda)\) piercing points for the family \(S_i^\lambda\) by the lemma. For each original member \(P_i\) select, independently for each \(\lambda\), one list point in \(S_i^\lambda\). Group the polytopes according to their vectors of choices. The number of groups is at most

\[
 \prod_{\lambda\in\Lambda} N(r_\lambda)
 \le M(c),
\]

with the empty product equal to \(1\).

In each nonempty group \(J\), put \(m_j=\min_{i\in J}b_{ij}\). For each \(\lambda\) the common label supplies a point \(y\in H_\lambda\) satisfying \(y_j\le\lambda_j b_{ij}\) for all \(i\in J\) and \(j\in I_\lambda\). Hence \(y_j\le\lambda_jm_j\); summing gives \(\lambda\cdot m\ge0\). Because the \(\lambda\)'s generate the cone \(C\), we have \(\eta\cdot m\ge0\) for every nonnegative \(\eta\) satisfying \(A^\mathsf T\eta=0\).

The classical Farkas lemma (see [Schrijver, 1986](https://ir.cwi.nl/pub/10206)) says that this condition is equivalent to feasibility of \(Ax\le m\). Such an \(x\) belongs to every \(P_i\) in the group. Selecting one point for each nonempty group gives a transversal of at most \(M(c)\) points for the original finite family.

### Arbitrarily infinite families

Let \(X=\mathbb R^d\cup\{\infty\}\) be the one-point compactification and put \(M=M(c)\). For each polytope define

\[
 Z_i=\{(x_1,\ldots,x_M)\in X^M:x_j\in P_i\text{ for some }1\le j\le M\}.
\]

Every \(P_i\) is compact in \(\mathbb R^d\), hence closed in \(X\) and disjoint from \(\{\infty\}\). Thus \(Z_i\) is closed in \(X^M\), being a finite union of inverse images under coordinate projections. By the finite result, any finite subfamily of the \(Z_i\) has a common tuple, padding a finite transversal with \(\infty\) if needed. The sets \(Z_i\) have the finite intersection property in the compact space \(X^M\), so there is a tuple in their full intersection. Deleting the occurrences of \(\infty\) and any repeated points yields a transversal of at most \(M(c)\) points for the whole family.

This proves the theorem, with no countability or uniform diameter assumption.

## Related Work

Grünbaum's *On Intersections of Similar Sets* (1959), as credited by Nielsen in §3.2.2 of the [journal paper](https://doi.org/10.1016/S0304-3975(00)00227-9), settles the homothetic subcase. Nielsen also discusses fat objects and translates. [Nielsen (2000)](https://doi.org/10.1016/S0304-3975(98)00336-3) and [Mandal et al. (2012)](https://arxiv.org/abs/1212.0640) use symbolic Gallai numbers in their respective bounds. The later [Bazargani–Biniaz–Bose (2022), Corollary 1](https://cglab.ca/~biniaz/papers/Piercing-Convex.pdf#page=8) gives an \(O(\alpha)\) bound for pairwise intersecting planar \(c\)-oriented \(\alpha\)-fat polygons. The theorem here requires neither fatness nor homothety. It supplies a uniform bound without claiming sharpness, algorithmic optimality, or a bound where the orientations vary arbitrarily.

## AI Usage

OpenAI Dot developed the reduction to positive dependencies, the grid argument, and the mathematical proof, and prepared the exposition.

## AI Reviewers

A separate OpenAI researcher independently checked the full argument, including the compactness step, and directly inspected both archived original question pages (1998 and 2001). A scoped literature and priority search did not identify an earlier answer to the unrestricted question among the sources examined. No exhaustive priority guarantee, human peer review, or formal proof-assistant verification is claimed.
