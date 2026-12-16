# The regular 11-gon case of the Akiyama–Nakamura volume conjecture

**Theorem.** Every convex Alexandrov folding of a regular 11-gon of area one has volume strictly less than \(2/125=0.016\). In particular none attains the ADO octahedron's volume, which exceeds \(0.05584679\). This is a comparison, not a determination of the exact maximum for the 11-gon.

The conjecture is stated by [Kano, Ruiz and Urrutia (2007), §3.3, p.20](https://gorogoro.cis.ibaraki.ac.jp/web/papers/Akiyama-Article.pdf#page=20). [Akiyama and Nakamura, *Foldings of Regular Polygons to Convex Polyhedra III* (2004)](https://jin-akiyama.com/papers_eng.html) treats classifications for regular polygons, including this side count. This note establishes an explicit volume bound via an exact reconstruction and verification and makes no priority claim for the combinatorial pattern.

## 1. One parameter and one intrinsic net

A gluing tree for a regular 11-gon is a path: degree at least three would identify three boundary wedges, each of angle at least \(9\pi/11\), in contradiction to the \(2\pi\) cone-angle limit. In the path case the boundary identification is the perimeter-halving gluing \(s\sim2t-s\), in side-length units \(s\bmod11\); see [Demaine, Demaine, Lubiw and O'Rourke, §9](https://arxiv.org/pdf/cs/0007019#page=52). Rotation, reflection and exchanging the two poles reduce \(t\) to \([0,1/4]\). At \(t=0\) the boundary pairing is the original polygon's reflection symmetry; the double is flat and has volume zero.

For \(t>0\), label the corner classes \(0,\ldots,10\), the poles \(11,12\), and the two boundary representatives of label \(j\) by \(j^\pm\) at \(s=t\pm r_j\). Take
\[
 (r_0,\ldots,r_{12})
 =(t,1-t,2-t,3-t,4-t,5-t,5+t,4+t,3+t,2+t,1+t,0,11/2).
\]
Both signs agree at a pole. In order around the sheet the 24 marks are
\[
0^-,11,0^+,1^+,10^+,2^+,9^+,3^+,8^+,4^+,7^+,5^+,6^+,12,
6^-,5^-,7^-,4^-,8^-,3^-,9^-,2^-,10^-,1^-.
\]
The 22 triangles, using folded labels for readability, are
\[
\begin{gathered}
[0,1,10],[0,1,11],[0,6,10],[0,6,12],[0,11,12],\\
[1,2,3],[1,2,10],[1,3,4],[1,4,5],[1,5,11],\\
[2,3,9],[2,9,10],[3,4,8],[3,8,9],[4,5,7],[4,7,8],\\
[5,6,7],[5,6,12],[5,11,12],[6,7,8],[6,8,9],[6,9,10].
\end{gathered}
\]
Every edge is the direct chord using its plus representatives, except: use two minus representatives for \([1,2], [1,3], [1,4], [1,5], [2,3], [3,4], [4,5]\); use the minus side for the first vertex of \([1,11],[5,11],[5,12]\). An edge on the boundary has both seam occurrences in the original net. The explicit edge records in the generator remove any ambiguity.

The generator verifies this net without relying on samples. It checks the cyclic order by the signs of all affine gaps at \(t=0,1/4\), checks the side containing each representative, and successively inserts the purported chords in the cyclic boundary polygon. An interior chord splits exactly one cell and joins points not on a common source side. All cells are triangles, their labels are precisely the displayed faces, no triangle is degenerate for \(0<t\le1/4\), and the boundary pairing has the correct seam edges. What remains is to realize these triangles as a convex hull for every parameter.

## 2. An exact polynomial reconstruction

Give the source sheet circumradius one. Put \(c=\cos(2\pi/11)\), \(g=1-c^2>0\). We use triples in the diagonal metric \(\mathrm{diag}(1,g,g)\); multiplying each of the last two coordinates by \(\sqrt g\) gives physical Euclidean coordinates. The field is \(\mathbb Q(c)\), with
\[
32c^5+16c^4-32c^3-12c^2+6c+1=0,\qquad 4/5<c<9/10.
\]
The polynomial follows by summing the eleventh roots of unity and is increasing in this isolating interval. All quantities compiled by the generator are computed exactly in this field.

Gauge the folded vertices by \(p_{11}=0\), \(p_{12}\) on the positive first axis and \(p_2\) in the first two coordinate directions with positive second coordinate. This leaves 33 coordinates. Write \(p=p^0+t h\), with exactly flat base
\[
 p_j^0=\left(1-\cos\frac{2\pi j'}{11},\
 \frac{\sin(2\pi j'/11)}{\sin(2\pi/11)},0\right),\quad j'=\min(j,11-j),
\qquad p_{11}^0=0,\quad p_{12}^0=(1+\cos(\pi/11),0,0).
\]
Every chord length square is \(\ell_{e,0}+\ell_{e,1} t+\ell_{e,2}t^2\) by linear side interpolation. Its value at \(0\) equals \(\|\Delta p_e^0\|_g^2\), which is checked exactly. Dividing the length-square difference by \(t\) gives
\[
A_e h-\ell_{e,1}+t\bigl(\|\Delta h_e\|_g^2-\ell_{e,2}\bigr)=0,
\qquad A_e h=2\langle\Delta p_e^0,\Delta h_e\rangle_g.
\]
The exact rank of \(A\) is 23. For each of its ten dependent rows, subtract the exact linear combination of independent rows and divide by \(t\) a second time, checking that the same combination of \(\ell_{e,1}\) vanishes. The new 33-variable system \(F(t,h)=0\) is affine in \(t\), has polynomial coefficients, and is equivalent to all length equations for \(t>0\). This normalization also allows certificates on the box that reaches the flat endpoint.

## 3. Interval certificates

Replay with SymPy and Node.js:
~~~sh
python3 generate_hendecagon_tables.py | node verify_hendecagon.js
~~~
The first command constructs all polynomial tables exactly and verifies the geometric identities in §§1, 2 and 4. The second uses directed-rounded interval arithmetic at a fixed-point precision of 100 bits. Floating-point operations only propose chart centers, preconditioners and box widths. All successful checks use intervals with integer endpoints in units of \(2^{-100}\).

For a closed parameter interval \(T\) with midpoint \(m\), let \(U\) be the proposed \(h\)-box, \(h_*\) its proposed center and \(C\) the exact dyadic approximation to the inverse midpoint Jacobian. Set
\[
E=I-CF_h(T,U),\qquad
Z=h_*-CF(m,h_*)-CF_t(h_*)(T-m)+E(U-h_*).
\]
The checker requires \(\|E\|_\infty<1\) and \(Z\subset\operatorname{int} U\). These imply that \(C\) is invertible, and the contraction \(h\mapsto h-CF(t,h)\) has a unique fixed point in \(U\) for every \(t\in T\). The trilinear orientation determinant for a triangle and an outside vertex is a polynomial in \(t,h\) times \(g t\); the generator also cancels any further polynomial factor \(t\). For positive \(t\) this preserves sign. The checker proves positivity for each of the 220 normalized tests on the whole chart, either directly or by the mean value theorem. In the latter case, the same contraction gives a midpoint error at most \(\|CF(m,h_*)\|_\infty/(1-\|E\|_\infty)\), and the proposed derivative \(w\) is validated by
\[
\|h'-w\|_\infty\le
\|(E-I)w-CF_t(T,U)\|_\infty/(1-\|E\|_\infty).
\]
This is the residual bound for \(F_hh'=-F_t\), not numerical sampling of support signs.

If every orientation test is positive, each oriented triangle supports the convex hull and 22 is the maximal number of facets for 13 vertices. The matching edge lengths and the planar incidence checks therefore give the prescribed intrinsic gluing as the boundary of this convex hull. Alexandrov uniqueness applies to this complete intrinsic metric, so there cannot be another volume for the same parameter.

The final chart is handled separately in §4. The other charts result from deterministic bisection and cover the entire closed interval from \(0\) to the left end of the final chart. The checker includes the volume test on the entire box of each chart: the sum of the signed facet determinants, with the factor \(g t\) restored, has absolute value less than \(123/250\). This means \(V_{\rm raw}<41/500\), where the raw sheet has circumradius one. For \(S=(11/2)\sin(2\pi/11)\), the verifier checks \((41/500)^4<(2/125)^4(S^2)^3\) by directed rational inequalities in \(g\), so \(V_{\rm unit}=V_{\rm raw}/S^{3/2}<2/125\).

## 4. Exact geometry at the endpoint and coverage right up to it

At \(t=1/4\) there is an exact model with two parallel layers. Put \(m_0=\pi/11\), \(a=\cos m_0\), and use the following labels and angles:
\[
\begin{array}{c|rrrrrrrrrrr}
 j&0&1&2&3&4&5&6&7&8&9&10\\
 k_j&-5&-4&-2&0&2&4&5&3&1&-1&-3
\end{array}
\]
Set \(x_j=a\sin(k_jm_0)\), \(y_j=a\cos(k_jm_0)\), with height zero for \(0,6,7,8,9,10\) and height \(h_0>0\) for \(1,\dots,5\). The squared gap \(h_0^2\) is the squared length of edge \([0,1]\) minus its squared horizontal difference. Put the two poles at \((\mp X_P,Y_P,Z_P)\), with
\[
 X_P=\frac34\sin(6m_0)+\frac14\sin(4m_0).
\]
The common point \((Y_P,Z_P)\) is an intersection of two circles with centers \((y_0,0)\) and \((y_1,h_0)\); their squared radii are \(\ell_{0,11}^2-(x_0+X_P)^2\) and \(\ell_{1,11}^2-(x_1+X_P)^2\), where \(\ell_{i,j}\) denotes the actual endpoint chord length. The generator verifies all 33 endpoint length squares symbolically from these quantities. In particular \(a=-\cos(10\pi/11)\) lies in \(\mathbb Q(c)\), and \(\sin(m_0)=\sqrt g/(2a)\), so every required squared expression is an exact element of that field. The verifier constructs the circle intersection using interval square roots and finds its gauged \(h\) inside the final contraction box at \(t=1/4\).

The structurally coplanar sets at this model are
\[
\{1,2,3,4,5\},\quad \{0,6,7,8,9,10\},\quad
\{0,6,11,12\},\quad \{1,5,11,12\}.
\]
The corresponding 22 orientation tests are classified from these sets in the generator. On the final chart the checker proves that each of these normalized determinants has strictly negative derivative along the validated branch. Since each is exactly zero at \(t=1/4\), each is strictly positive before it on this chart. All other signs are certified strictly over the entire closed final chart.

At the endpoint itself, the coplanar pentagon and hexagon are convex polygons on their respective circles, with the displayed triangles as fans. The other two coplanar sets each form a convex quadrilateral: two disjoint parallel segments each meet the reflection plane \(x=0\) at its midpoint, and their endpoints in the listed orientation determine the two triangles. Thus none of the intended triangles overlaps another, and all lie on supporting faces. Every intended triangle is nondegenerate by its chord lengths. Completing these triangulations of supporting faces, if needed, would produce a triangulation of the whole convex hull boundary with 13 vertices; Euler already accounts for its 22 triangles, so no further faces are possible. This proves that the model realizes the gluing at \(t=1/4\) itself.

The final exact replay uses one final chart of width \(2^{-17}\) and 729 other charts, with maximal bisection depth 15; 389 charts use at least one derivative sign test. No assertion about the location or exact value of the maximal volume is made.
