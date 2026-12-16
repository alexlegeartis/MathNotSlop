# A Volume Bound for Folds of the Regular Nonagon (2007)

**Theorem.** Every convex Alexandrov folding of a unit-area regular nonagon has volume less than 0.0222.

This is the \(n=9\) comparison for the Akiyama–Nakamura conjecture as stated by [Kano, Ruiz, and Urrutia, §3.3](https://www.matem.unam.mx/~urrutia/online_papers/Akiyama-Article.pdf#page=20). The related [Akiyama–Nakamura III (2004)](https://jin-akiyama.com/paper_eng.html) concerns regular-polygon gluing classifications; we claim neither priority for the perimeter-halving classification nor priority for the resulting crease pattern. The constructive method follows the heptagon argument in the project but uses a different exact endpoint. A numerical scout proposed the net and starting coordinates; no sample certifies any cell.

## 1. The intrinsic net

The gluing graph of a convex polygon is a tree, as in [Demaine–Demaine–Lubiw–O’Rourke, §4](https://arxiv.org/pdf/cs/0007019). No three boundary wedges of the regular nonagon can meet because the smallest angle is \(7\pi/9\). The gluing tree is therefore a path, and the two halves of the perimeter must be paired by arclength. In side units \(s\) modulo 9 the involution is \(s\mapsto 2t-s\). Rotating the sheet, exchanging the two poles, and reflecting the sheet reduce \(t\) to \([0,1/4]\). At \(t=0\) sheet reflection gives the doubly covered half-nonagon, with zero volume.

Use corner labels \(0,\ldots,8\) and pole labels \(9,10\). The plus and minus representatives are \(t+r_j,t-r_j\), with
\[
(r_0,\ldots,r_{10})=
(t,1-t,2-t,3-t,4-t,4+t,3+t,2+t,1+t,0,9/2).
\]
The 18 proposed triangles, written using increasing labels, are
\[
\begin{array}{rrrrrr}
(0,1,8)&(0,1,9)&(0,5,8)&(0,5,10)&(0,9,10)&(1,2,3)\\
(1,2,8)&(1,3,4)&(1,4,9)&(2,3,7)&(2,7,8)&(3,4,6)\\
(3,6,7)&(4,5,6)&(4,5,10)&(4,9,10)&(5,6,7)&(5,7,8).
\end{array}
\]
For the edges \((1,2),(1,3),(1,4),(2,3),(3,4)\) use two minus representatives. For \((1,9),(4,9),(4,10)\) use the minus representative of the lower label and the plus representative of the other. Use two plus representatives for all other edges.

The table generator checks the cyclic order of the 20 marked boundary points on the entire half-open interval \(0<t\le 1/4\), because all arclength gaps are affine and nonnegative at 0, positive at \(1/4\). It inserts every chosen interior chord into exactly one current region, checks that no such chord lies on an original side, and checks nondegeneracy of the resulting regions and their exact triangle labels. It also checks the opposite direction occurrences of every boundary pair and of every oriented triangle edge. A boundary-interval edge needs its two occurrences in the planar triangulation, both with the correct length by arclength pairing. This proves that the chosen lengths define the displayed intrinsic triangulation without assuming the existence of a straight spatial edge for any proposed chord.

## 2. Certifying a convex realization

Work at circumradius 1. Let \(c=\cos(2\pi/9)\), the unique root of \(8c^3-6c+1\) larger than \(1/2\), and \(g=1-c^2\). Use spatial coordinates with metric \(\operatorname{diag}(1,g,g)\). The edge squares of the intrinsic net are \(L_e(t)=\ell_{e,0}+\ell_{e,1}t+\ell_{e,2}t^2\) in \(\mathbb Q(c)[t]\), from linearly interpolating sheet sides. We fix vertex 9 at the origin, vertex 10 on the first coordinate axis, and vertex 4 in the first two coordinate directions. The flat placement \(p^0\) uses \((1-\cos(2\pi j'/9),\sin(2\pi j'/9)/\sqrt g,0)\) for \(j'=\min(j,9-j)\), and pole coordinates \(0\) and \((1-\cos(8\pi/9),0,0)\). The generator checks every \(\ell_{e,0}=|\Delta p^0_e|_g^2\).

Put \(p(t)=p^0+t h\) with 27 free entries in \(h\). For \(t>0\) all length equations become
\[
 A_e h-\ell_{e,1}+t\bigl(|\Delta h_e|_g^2-\ell_{e,2}\bigr)=0,\qquad
 A_e h=2\langle\Delta p^0_e,\Delta h_e\rangle_g.
\]
The exact rank of the planar part is 19. Subtract the exact linear combinations of those 19 independent rows from each of the other eight rows. The generator checks that the first-order edge constant cancels in every dependent row; dividing those rows by \(t\) leaves a polynomial system \(F(t,h)=0\), affine in \(t\), equivalent to all lengths for positive \(t\).

For a closed cell \(T\) with midpoint \(m\), the checker uses a proposed dyadic midpoint \(h_*\), a Cartesian box \(U\), and a proposed preconditioner \(C\). It certifies, by **directed 100-bit fixed-point integer intervals**, that
\[
E=I-CF_h(T,U),\quad \|E\|_\infty<1,\qquad
h_*-CF(m,h_*)-CF_t(h_*)(T-m)+E(U-h_*)\subset\operatorname{int}(U).
\]
Thus the fixed-point map has exactly one root in \(U\) for every \(t\in T\); the derivative bound makes \(C\) invertible. The same norm bounds the true derivative \(h'(t)\) by first proposing \(w_*\), then using the residual of \(F_hh'+F_t=0\):
\[
\|h'-w_*\|_\infty
 \le \|(E-I)w_*-CF_t(T,U)\|_\infty/(1-\|E\|_\infty).
\]
At the midpoint the root is within \(\|CF(m,h_*)\|_\infty/(1-\|E\|_\infty)\) of \(h_*\). This supports a Taylor enclosure of a face determinant when direct Cartesian interval evaluation is too wide. Binary64 values only propose the box, the preconditioner, and the approximate derivative. Acceptance is decided by directed intervals.

For each oriented triangle and every other vertex the checker tests the positive orientation determinant, removing its known factor \(gt\), and a further factor of \(t\) if the constant polynomial slot vanishes identically. Strictly positive orientation tests give 18 distinct triangular supporting facets of a convex hull on at most 11 vertices. Such a hull has at most 18 facets, by Euler's formula, so the displayed triangles are exactly its boundary. The certified equal edge lengths and the intrinsic net from §1 identify the Alexandrov folding. The construction does not require a connected choice of orientation, root, or box across different cells: each certified convex realization of an individual metric agrees up to rigid motion by Alexandrov uniqueness.

## 3. Exact terminal cell

At \(t=1/4\) the reflection \(s\mapsto5-s\pmod9\) pairs
\[
A=(0,5),\quad B=(1,4),\quad C=(2,3),\quad D=(6,8),\quad E=(9,10),
\qquad F=7\ \text{fixed}.
\]
Place each pair at signed heights \(\pm h_P\) above its center in the reflection plane. The generator obtains their squared heights and their signed height products from parallel planar half-differences of the corresponding sheet points, with plus, minus, minus, plus, plus representatives respectively. Take \(h_A,h_B,h_C,h_E>0,\ h_D<0\). Subtracting the squared height difference from a prescribed edge square gives a squared planar center distance; multiple prescribed realizations of the same center distance are checked equal in \(\mathbb Q(c)\).

For \(A,D,F\) the centers of the plus-side representatives, and \(F\) itself, form an ordered collinear triple. Let \(D=(d,0)\), \(A=(0,0)\), \(F=(rd,0)\) with \(r>1\); the exact \(d^2,r\) come from this sheet projection. Use the known \(AB,BD\) to get \(B\)'s first coordinate and absolute second coordinate; use \(CD,CF\) to get \(C\)'s coordinates. Put both above this axis. The generator verifies the \(BC\) distance by checking that the required product of their positive second coordinates is positive and has the correct square in \(\mathbb Q(c)\). Finally \(AE,BE\) place \(E\) by circle intersection. All remaining net lengths are included in these checks. The interval checker tries the two choices for \(E\) and the two spatial handedness choices, gauges the resulting exact points and checks that the matching solution is inside the terminal contraction box.

The endpoint's coplanar groups are the pentagon \((0,8,7,6,5)\) and three quadrilaterals \((1,2,3,4)\), \((0,9,10,5)\), and \((1,9,10,4)\). The pentagon is exactly the plus-side patch of five distinct regular nonagon side midpoints, with the same transverse directions. Each quadrilateral consists of two distinct reflected pairs, hence two parallel segments, and is triangulated along its indicated diagonal. The corresponding 12 normalized determinants vanish exactly at \(t=1/4\); their derivatives are certified strictly negative on \([1/4-2^{-18},1/4]\), giving strict signs on its interior. Every other test remains positive all the way through the endpoint. At the endpoint the coalesced face groups are genuine convex polygons tiled by the stated triangles. Each contour edge also belongs to a second listed supporting face, by the triangulation incidence, so no facet is missing from the connected hull facet graph. Thus the endpoint metric is realized too.

## 4. Bounds and replay

The checker sums the oriented facet determinants and bounds the absolute value of the sum by \(0.654\) on every exact cell. In the chosen coordinate gauge the generator factors out \(gt\), which the checker restores. Dividing by six gives raw volume \(<0.109\). The sheet area is \(S=(9/2)\sqrt g\); it checks the exact inequality \((0.109)^4<(0.0222)^4(S^2)^3\), so the unit-area volume is \(<0.0222\). The flat endpoint has zero volume. This comparison excludes ties with the square as well as greater volumes.

Replay from the two source files (Python with SymPy, and Node.js):
```sh
set -o pipefail
python3 generate_nonagon_tables.py | node verify_nonagon.js
```

- Generator SHA-256: `c9949cf602bbf75d9fb065d43844a29a03603943f915d1963190c2efeacaca2c`.
- Checker SHA-256: `eacd0b75e18b91eafbaaef7dd4088d953ee9ef72af0655c661d94c9fe32e88b1`.
- Exact replay: 426 ordinary closed cells, 425 bisections, maximum depth 15, and one terminal cell. The outward raw volume enclosure on accepted cells was at most 0.10876460676527165 (decimal displayed for orientation; the verifier uses an exact rational cap).
