# An exact finite formula for planar variation and the half-perimeter identity

[Original open question](https://arxiv.org/pdf/2206.00986v1#page=16), with the finite-computation desideratum on p.14 of the same preprint.

## Convex vertices

Let \(z_1,\ldots,z_m\) be the vertices of a convex polygon in cyclic order, put \(z_{m+1}=z_1\), and let \(f:\sigma\to\mathbb C\). The lower bound
\[
V(f;\sigma)\ge \tfrac12\sum_{j=1}^m|f(z_{j+1})-f(z_j)|
\]
is Theorem 2.24 of \cite{dls2022}: repeat the polygonal cycle and let the number of repetitions tend to infinity.

For the other direction use the elementary Euclidean projection identity
\[
|a-b|=\frac14\int_0^{2\pi}\int_{\mathbb R}
  |\mathbf 1_{\operatorname{Re}(e^{-it}a)>s}
  -\mathbf 1_{\operatorname{Re}(e^{-it}b)>s}|\,ds\,dt.
\]
For fixed \(t,s\), let \(A\) be the set of source vertices whose \(f\)-values lie in the indicated target half-plane. If \(A\) is neither all nor empty, it is the disjoint union of \(r\) nonempty cyclic runs, where
\[
r=\tfrac12\sum_{j=1}^m|\mathbf 1_A(z_{j+1})-\mathbf 1_A(z_j)|.
\]
For the constant cases set \(r=0\). Each run can be strictly separated from the other vertices by a line through the interiors of its two bounding polygon edges. Each such cut indicator has variation at most one. For every list \(S\) of source vertices, therefore,
\[
\operatorname{cvar}(\mathbf 1_A,S)\le r\operatorname{vf}(S).
\]
Integrating and using the projection identity yields
\[
\frac{\operatorname{cvar}(f,S)}{\operatorname{vf}(S)}
\le \frac14\int_0^{2\pi}\int_{\mathbb R}r\,ds\,dt
=\tfrac12\sum_{j=1}^m|f(z_{j+1})-f(z_j)|.
\]
This proves equality for all complex-valued \(f\), and answers the original question affirmatively. Taking the supremum over finite subsets also gives \(V(f;\Gamma)=\tfrac12\) times the ordinary cyclic variation along any strictly convex closed plane curve \(\Gamma\), with infinite values allowed.

## Arbitrary finite sets

Now let \(\sigma=\{z_1,\ldots,z_m\}\) be any nonempty finite planar set. A strict affine cut \(C\subset\sigma\) is the intersection with an open half-plane whose boundary avoids all points of \(\sigma\). Set
\[
d_C(i,j)=|\mathbf 1_C(z_i)-\mathbf 1_C(z_j)|,
\qquad d_{ij}=|f(z_i)-f(z_j)|.
\]
Empty and full cuts may be omitted. For a singleton the variation is zero. Otherwise the exact finite linear program is
\[
V(f;\sigma)=\min_{\lambda_C\ge0}
\left\{\sum_C\lambda_C:
\sum_C\lambda_C d_C(i,j)\ge d_{ij}\quad(i<j)\right\}.
\]
It is feasible since each distinct pair can be strictly separated. Each cut indicator has variation at most one, so the displayed constraints applied to each successive pair of an arbitrary list give the upper bound by every feasible objective.

For the converse take arbitrary nonnegative integer multiplicities \(n_{ij}\), not all zero. Regard them as \(N=\sum n_{ij}\) pairs, with repetition, say \((p_l,q_l)\). Let \(k=\max_C\sum n_{ij}d_C(i,j)\) be the largest strict crossing count over cuts. Alternate \(p_l,q_l\) for \(2M\) steps in block \(l\), beginning and ending at \(p_l\), and connect successive blocks by a single segment. This list has curve variation at least \(2M\sum n_{ij}d_{ij}\).

Fix a line \(\ell\). Each block contributes at most \(2M\) components of the inverse image of \(\ell\) if its endpoints lie on opposite sides, at most \(M+1\) if exactly one endpoint lies on \(\ell\), at most one if both lie on it, and zero otherwise. Take two sufficiently small opposite parallel offsets to \(\ell\), avoiding every vertex. The average strict separation indicator of the two offsets for a given pair is \(1,1/2,0,0\) in these four cases respectively. Each offset has count at most \(k\). Hence the block components total at most \(2Mk+N\); the connectors add at most \(N\) more, including segments lying on \(\ell\). The crossing definition of variation factor gives
\[
\operatorname{vf}(S)\le 2Mk+2N.
\]
Letting \(M\to\infty\), we obtain
\[
 \sum n_{ij}d_{ij}\le V(f;\sigma)\max_C\sum n_{ij}d_C(i,j).
\]
Clearing denominators and passing to a limit proves the same inequality for arbitrary nonnegative real weights. In particular every feasible vector in the dual linear program
\[
\max_{w_{ij}\ge0}\left\{\sum_{i<j} w_{ij}d_{ij}:
\sum_{i<j}w_{ij}d_C(i,j)\le1\quad(C)\right\}
\]
has objective at most \(V(f;\sigma)\). Finite linear programming duality proves equality.

All cuts can be enumerated effectively: partition the normal directions at the pairwise projection-equality angles, use one generic direction per interval, and consider its projection-order gaps. Any strict cut survives a small perturbation to such a generic direction. There are \(O(m^2)\) angles and \(O(m)\) thresholds each, so this gives an explicit \(O(m^3)\) enumeration including collinear input. With algebraic inputs the finite linear program has an exact algebraic optimum; in general it is a finite real-arithmetic formula.

The original Theorems 2.24 and 2.25 establish respectively the lower bound and three-point equality. Independent OpenAI Dot review checked both arguments.
