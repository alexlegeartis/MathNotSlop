# The Centre-Simplex Volume Ratio and Its Extremizers (1995)

## Original question and theorem

For a centrally symmetric convex \(n\)-body \(C\), let \(V_c(C)\) be the largest volume of an inscribed \(n\)-simplex with the centre \(c\) as one vertex, and \(V(C)\) the largest unrestricted simplex volume. [Gritzmann–Klee–Larman (1995), §7A, p. 512](https://link.springer.com/content/pdf/10.1007/BF02574058.pdf#page=36) define \(f(C)=\rho(C)/\rho_0(C)=V_c(C)/V(C)\) and ask:

> “What is the range of \(f(C)\) as \(C\) ranges over centrally symmetric \(n\)-bodies, and for which \(n\)-bodies are the extreme values attained?”

**Theorem.** For every \(n\ge1\) the exact range is \([1/(n+1),1/2]\), and the upper endpoint is attained exactly by affine crosspolytopes. All lower-endpoint bodies, up to affine normalization, arise by the following construction.

Let \(e_1,\ldots,e_n\) be the standard basis, \(s=\sum_i e_i\), and start with \(V_0=\{\pm e_1,\ldots,\pm e_n,\pm s\}\), \(P_0=\operatorname{conv}V_0\). At each step choose any \(x_k\) in the explicit bounded polytope
\[
 Z(V_k)=\bigcap_{v_1,\ldots,v_{n-1}\in V_k}
 \{x:|\det(v_1,\ldots,v_{n-1},x)|\le1\}.
 \tag{1}
\]
Adjoin \(\pm x_k\) to obtain the next finite list \(V_{k+1}\) and polytope \(P_{k+1}=\operatorname{conv}V_{k+1}\). For \(n=1\) the empty tuple in (1) means \(|x|\le1\). Allow all finite sequences and the closed increasing unions of countably infinite sequences. This gives exactly the normalized lower-endpoint class. For \(n=2\) it consists of the affine-regular hexagon; for \(n\ge3\) it includes distinct polytopes and nonpolytopal bodies. The separate cube-evaluation question is not addressed.

## The bounds and upper equality

Translate the centre of \(C\) to zero. Set
\[
 D(C)=\max_{x_i\in C}|\det(x_1,\ldots,x_n)|,\qquad
 A(C)=\max_{x_i\in C}\left|
 \det\begin{pmatrix}1&x_0^T\\\vdots&\vdots\\1&x_n^T\end{pmatrix}\right|.
\]
Both are positive maxima and \(f(C)=D(C)/A(C)\). Expanding the second determinant along its first column yields \(A\le(n+1)D\).

After normalizing a \(D\)-maximizing tuple to \(e_1,\ldots,e_n\), we have \(D=1\) and \(\pm e_i\in C\). The simplex \(-e_1,e_1,e_2,\ldots,e_n\) gives \(A\ge2\).

If \(A=2\), for each \(x\in C\) choose signs \(\epsilon_i\) so \(\epsilon_i x_i=-|x_i|\). The affine determinant of the simplex with vertices \(x,\epsilon_1e_1,\ldots,\epsilon_ne_n\) has magnitude \(|1-\sum_i\epsilon_i x_i|=1+\|x\|_1\), by the rank-one determinant identity. Thus \(\|x\|_1\le1\) and \(C=B=\operatorname{conv}\{\pm e_i\}\). Conversely, on \(B\) both maxima occur at vertex tuples by separate convexity. An independent \(n\)-tuple has determinant magnitude \(1\), and every nondegenerate simplex of \(n+1\) vertices uses all coordinate axes with exactly one antipodal pair, giving affine determinant magnitude \(2\). Hence \(f(B)=1/2\).

## Lower equality and normalization

Suppose \(A=(n+1)D\) and choose an affine-determinant-maximizing simplex \(x_0,\ldots,x_n\). The \(n+1\) signed maximal minors in its first-column expansion all have equal sign and magnitude \(D>0\). Their vector is in the kernel of the transpose of the matrix with rows \(x_i^T\) (expand determinants with a repeated column). Hence \(\sum_i x_i=0\). Every \(n\) vertices form a basis. Send \(x_1,\ldots,x_n\) to \(e_1,\ldots,e_n\), so \(D=1\), \(x_0=-s\) and \(P_0\subset C\).

Conversely, if a centrally symmetric body contains \(P_0\) and all its \(n\)-tuples have determinant magnitude at most \(1\), then \(D=1\) and the seed simplex \(-s,e_1,\ldots,e_n\) gives \(A=n+1\). This is the intermediate determinant criterion. The next steps give a forward parametrization without evaluating either simplex maximum.

## The recursive classification

A nonzero seed-vector determinant uses distinct coordinate vectors, with at most one \(s\) up to signs, and has magnitude \(1\). Thus all determinants on \(P_0\) obey the bound by separate convexity.

At each step a determinant from the new list contains zero, one, or at least two occurrences of the new line \(\mathbb Rx_k\). The first case is bounded by induction, the second is bounded by (1), and the third vanishes. Multilinearity passes the bound to the convex hull. Every allowed region lies in \([-1,1]^n\) by the initial coordinate slabs, and contains \(P_k\), so choices always exist. The \(P_k\) are nested, bounded, and full-dimensional. Their closed increasing union is their Hausdorff limit by compactness, and the determinant bound passes to the limit. Every such body therefore attains the lower endpoint.

Conversely, normalize a lower-endpoint body \(C\) as above. Enumerate a countable dense subset as \(x_0,x_1,\ldots\), or simply its vertices if it is polytopal. As every current vector is in \(C\) and every \(n\)-tuple from \(C\) obeys the bound, each proposed point lies in the prescribed set (1). The resulting limit or final polytope is \(C\). All choices are finite linear inequalities depending on already chosen vectors, and the output family exhausts the equality class.

## Geometry of that class

For \(n\ge2\) the initial allowed region is exactly
\[
 Z_n=\{x:|x_i|\le1,\ |x_i-x_j|\le1\ (i<j)\}.
 \tag{2}
\]
An independent \((n-1)\)-tuple of seed vectors consists either of coordinate vectors or of \(s\) and \(n-2\) coordinate vectors. Expansion shows its determinant with \(x\) is, up to sign, one coordinate or a difference of two coordinates, proving (2).

In dimension two, \(Z_2=P_0\) (the vertices are \(\pm e_1,\pm e_2,\pm s\)). In \(n\ge3\), \(e_1+e_2\) is allowed but is not in \(P_0\), since a representation \(as+\sum b_i e_i\) would require coefficient cost \((n-1)|a|+2|1-a|\ge2\), not at most \(1\). Adding its two signs gives a different normalized polytope with more vertices. To see the seed vertices persist for every extremizer, at \(e_i\) the active inequalities \(x_i\le1\) and \(x_i-x_j\le1\) (\(j\ne i\)) in (2) have independent normals. Any strictly positive combination uniquely supports the body at \(e_i\) and is interior to its normal cone. At \(s\) use the \(n\) active coordinate inequalities. Negatives follow by symmetry. Thus every lower extremizer has at least \(2(n+1)\) exposed corners.

The sandwich \(P_0\subset C\subset Z_n\) alone is insufficient in \(n\ge3\): \(Z_n\) contains \(e_1+e_2,e_1+e_3,e_2+e_3,e_4,\ldots,e_n\), with determinant magnitude \(2\).

To show freedom beyond polytopes, take \(u=3(e_1+e_2)/4\) and \(L(x)=x_1+x_2-x_3\). Then \(u\in\operatorname{int}Z_n\), \(L(u)=3/2\), and \(|L(v)|\le1\) on seed vectors. Choose \(\varepsilon>0\) with \(\overline B(u,\varepsilon)\subset\operatorname{int}Z_n\), \(\varepsilon<1/(4\sqrt3)\), and \(2\varepsilon(\sqrt n+1)^{n-1}<1\). For any nonempty compact convex \(H\subset \overline B(u,\varepsilon)\), set \(C=\operatorname{conv}(P_0\cup H\cup-H)\).

Determinants with at most one column from \(\pm H\) are bounded by the initial slabs. When two or more columns come from \(\pm H\), flip signs to bring two into the same ball, subtract one from the other, and use Hadamard's inequality. The changed column has norm at most \(2\varepsilon\), and all others have norm at most \(\sqrt n+1\), so the determinant magnitude is strictly below \(1\). By multilinearity the determinant bound holds throughout \(C\), making it a lower extremizer. With \(H=\overline B(u,\varepsilon)\), an open set of support directions near \(L/\|L\|\) exposes distinct points of the small sphere while \(P_0\) and \(-H\) are strictly behind. Hence this is nonpolytopal.

## Whole range and separate cube question

Minkowski interpolation \((1-t)B+tP_0\), \(0\le t\le1\), is Hausdorff-continuous. Both simplex determinant maxima are continuous by uniform continuity of determinants on bounded products, so \(f\) attains each intermediate value. For \(n=1\) the endpoints coincide.

For \(Q=[-1,1]^n\), let \(M_j\) be the maximum magnitude of a \(j\times j\) determinant with entries \(\pm1\). By vertex extremization \(D(Q)=M_n\) and \(A(Q)=M_{n+1}\); for the latter, row sign changes make any first column all \(1\). Thus \(f(Q)=M_n/M_{n+1}\), a classical maximum-determinant reformulation, not an evaluation of that sequence. The separate cube question remains untouched; see [Hudelson–Klee–Larman (1996)](https://doi.org/10.1016/0024-3795(95)00541-2).

## Related Work

The source credits [McKinney (1974)](https://doi.org/10.1112/S0025579300005763) for comparisons of body volume and maximal centre-as-vertex simplex volume; the full primary text was inaccessible in our priority search. [Lassak (2010)](https://doi.org/10.5486/PMD.2010.4581) studies geometric parameters of maximal simplices in normed balls. Targeted searches did not locate an earlier exact range and extremizer description for the ratio of the two simplex maxima. The classification is an exhaustive forward parametrization, not a finite list of affine types.

## AI Usage

OpenAI Dot developed the argument and prepared the exposition.

## AI Reviewers

An independent OpenAI Dot mathematical reviewer checked the primary formulation, determinant bounds, upper equality case, and constructive lower-endpoint classification. No human peer review or Lean formalization is claimed.
