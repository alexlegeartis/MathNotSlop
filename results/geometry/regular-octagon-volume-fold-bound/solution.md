# A Volume Bound for Folds of the Regular Octagon (2007)

Alexey Kravatskiy · 16 December 2026  
Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems  
Posted by Alexey Kravatskiy · Assisted by OpenAI Dot

**Theorem.** Every Alexandrov perimeter gluing of a unit-area regular octagon has volume \(<0.03\), below the square's maximum. The nonflat interval has two direct-chord triangulations with one exactly isolated simultaneous change of two creases.

## Source nets

Every possible gluing tree is a path because three boundary wedges would have total angle greater than \(2\pi\). Normalize boundary arclength by the side length, \(s\bmod 8\), with integer positions the polygon vertices. The interval of inequivalent pairings is
\[
 s\sim 2t-s,\qquad 0\le t\le\tfrac12.
\]
At \(t=0\) and \(1/2\), respectively, the matching is reflection in a diameter through opposite vertices or opposite side midpoints; these give flat doubles and volume zero.

For \(0<t<1/2\), mark the eight corner classes \(0,\ldots,7\) and the two poles \(8,9\). The two sheet representatives \(j^+,j^-\) of label \(j\) are \(s=t+r_j,t-r_j\), with
\[
 (r_0,\ldots,r_9)=(t,1-t,2-t,3-t,4-t,3+t,2+t,1+t,0,4).
\]
At poles their representatives coincide. The common 12 oriented triangles in both nets are
\[
 017,081,059,098,127,184,236,267,345,356,495,489 .
\]
The four special triangles on the left are \(075,576,132,143\), and on the right \(065,076,142,243\). Use two minus representatives for every edge within either net from \(\{12,13,14,23,24,34\}\), the minus representative of the lower-numbered endpoint and the plus of the other for \(18,48\), and two plus representatives for all other edges. In particular the flips replace \(57,13\) by \(06,24\). All these edges are direct source chords. The generator checks the 18 cyclic boundary marks, the 9 matched seam-edge classes, opposite orientations on both occurrences of each quotient edge, and that the chords divide \(P\) into the 16 positive-area triangles in each net. For the planar subdivision check, insert the nonboundary chords one at a time; each splits one current convex polygon. A triangle in the final partition degenerates only if its three distinct marks are all on one source side, which the generator excludes. The left and right abstract complexes are invariant under the source half-turn \(j\mapsto j+4\bmod 8\) and \(8\leftrightarrow9\).

## Exact metric and two interval charts

Use circumradius one. Let \(c=\cos(\pi/8)\) and \(g=1-c^2>0\), and work in coordinates with Euclidean metric \(\operatorname{diag}(1,g,g)\), so the actual coordinates are \((x,\sqrt g\,y,\sqrt g\,z)\). The algebraic field is \(\mathbb Q(c)\) with \(8c^4-8c^2+1=0\) and \(9/10<c<19/20\). Place \(p_8=0\), \(p_9\) on the first axis and \(p_2\) in the first two coordinates, leaving 24 unknown coordinates. Each squared edge length is obtained by exact linear interpolation in the source sides.

In the left chart put \(\tau=t\); in the right chart put \(\tau=1/2-t\). On each chart write \(p=p^0+\tau h\) where \(p^0\) is the flat double at \(\tau=0\). For \(j<8\), the left flat coordinates are
\[
 (1-\cos(i\pi/8),\ \sin(i\pi/8)/\sqrt g,\ 0),
 \quad i=2\min(j,8-j);
\]
on the right replace \(1\) by \(c\) and \(i\) by \(\min(|2j-1|,16-|2j-1|)\). In both cases \(p_8^0=0\), and \(p_9^0=(2,0,0)\) on the left or \((2c,0,0)\) on the right.

The exact generator verifies every flat squared length at \(\tau=0\). Upon dividing each edge equation by \(\tau>0\), the equations are
\[
 A_eh-\ell_{e,1}+\tau(|\Delta h_e|_g^2-\ell_{e,2})=0,\qquad
 A_eh=2\langle\Delta p_e^0,\Delta h_e\rangle_g.
\]
Each \(A\) has rank 17. For the seven dependent rows, exact combinations of pivot rows eliminate \(A_eh-\ell_{e,1}\); divide by another \(\tau\). This yields a square system \(F(\tau,h)=0\) with 17 rows affine in \(\tau\) and seven independent of \(\tau\), equivalent to the full intrinsic edge data for \(\tau>0\).

With Python, SymPy and Node.js installed, run:

    { printf '['; python3 generate_octagon_tables.py 0;
      printf ','; python3 generate_octagon_tables.py 1;
      printf ']'; } | node verify_octagon.js

The JavaScript checker uses 100-bit fixed-point directed-rounded interval arithmetic and exact quartic root bisection. Numerical Newton values and inverse Jacobians only propose candidates. On each proposed parameter interval \(T\), box \(U\), center \(h_*\), midpoint \(s\) and dyadic preconditioner \(C\), it verifies
\[
 E=I-CF_h(T,U),\quad \|E\|_\infty<1,\quad
 h_*-CF(s,h_*)-CF_\tau(h_*)(T-s)+E(U-h_*)\subset\operatorname{int}U.
\]
The first inequality implies \(C\) is nonsingular, so Banach's theorem yields a unique exact solution in \(U\) at each parameter. The exact derivative is the fixed point of \(w\mapsto w-C(F_hw+F_\tau)\) and is enclosed using \(\|E\|_\infty<1\); similarly enclose the true midpoint root. The generator provides the normalized oriented facet support polynomials: divide each actual determinant by \(g\tau\), and by one more \(\tau\) if its whole free constant coefficient vanishes. Positive normalized determinants therefore mean positive support for \(\tau>0\). The checker uses either direct interval evaluation or the midpoint enclosure plus the interval derivative along the exact root branch.

At every strictly supported parameter the 16 triangles are the actual facets: a hull with at most 10 vertices has at most 16 triangular facets, and the exhibited supporting triangles are distinct. Edgewise congruence and the source subdivision identify its intrinsic metric. Alexandrov uniqueness supplies the desired convex folding.

## Exact transition

Let \(s_0=111160461388/2^{38}\). Write \(T_L=[s_0-2^{-19},s_0+2^{-19}]\) and \(T_R=[1/2-s_0-2^{-14},1/2-s_0+2^{-14}]\) in the respective chart parameters. On both intervals the verifier proves positive support except possibly the four designated tests, and strict negativity of their derivatives. For the left chart those four are the tests \(1324,1432,5760,0756\), where \(ijkl\) means testing vertex \(l\) against the oriented triangle \(ijk\); on the right they are \(1423,2431,0657,0765\). In the left interval the exact test \(0756\) has opposite strict signs, positive then negative, at \(s_0\mp2^{-29}\). The unique root \(t_*\) lies within
\[
 0.4043994008534355<t_*<0.4043994045787258
\]
(with the exact bracket endpoints given above as dyadics). The root contraction box of this bracket is checked to be inside the left central box.

The left central chart defines a unique real-analytic branch by the analytic implicit function theorem because \(F_h\) is invertible throughout. At an exact sampled parameter \(s_0-2^{-20}\) the checker proves all facets strict and verifies that the enclosed root belongs to the same central box. Strictness then holds on an open neighborhood of this parameter. On that neighborhood the source half-turn descends to an intrinsic isometry of the fold and, by convex rigidity, extends to a spatial isometry. It permutes the two quadruples \(0567,1234\). The squares of the two physical four-point determinants are therefore equal on that open neighborhood and, by analyticity, throughout the connected chart. At \(t_*\) both determinants vanish. All four designated left tests vanish, and the negative derivatives force positive values immediately to its left, throughout the left central interval.

The checker encloses the exact switch coordinates from the narrow root bracket, verifies the four strict convex turns on each coplanar quadrilateral, and checks that the two source triangulations of each quadrilateral use the same four marked sheet vertices. Thus flipping its diagonal in the flat facet produces the identical intrinsic quadrilateral, so the exact same spatial positions satisfy the right edge data. The checker transforms the switch enclosure to the right normalized variables, proves it lies in the right central parameter/root box, and therefore identifies the same solution of the right system by uniqueness. Its four designated tests vanish at \(1/2-t_*\). Their strict negative derivatives make them positive for lower right-chart parameter, i.e. physical \(t>t_*\). The switch itself has the limiting convex hull with two quadrilateral facets and the unchanged intrinsic metric. This establishes the transition without trusting numerically inferred switch locations.

Closed intervals \([0,s_0-2^{-19}]\) in the left chart and \([0,1/2-s_0-2^{-14}]\) in the right chart are covered by exact adaptive bisection. The replay accepted 656 and 134 cells respectively (maximum depths 17 and 10). These intervals together with the validated transition charts and flat endpoints cover the entire gluing range.

## Volume and normalization

On every accepted ordinary or transition interval, the interval enclosure for the oriented facet determinant sum gives \(|6V_{\mathrm{raw}}|<84/100\), restoring the factors \(g\tau\) in the determinant. Positive orientation determines all facet signs consistently. At the switch, using either triangulation of its flat facets gives the same volume, also by continuity from the strictly supported side. The circumradius-one area is \(2\sqrt2\). Thus
\[
 V_{\mathrm{unit}}<\frac{0.14}{(2\sqrt2)^{3/2}}<0.03,
\]
where the last inequality is checked by comparing fourth powers. This is strictly below the square benchmark. The independent computational inputs are the exact symbolic generator and interval verifier named above, not any sampled approximation.

## References

1. J. Akiyama and G. Nakamura, *Foldings of Regular Polygons to Convex Polyhedra III: Regular Hexagons and Regular \(n\)-gons, \(n\ge7\)*, Thai J. Math. 2 (2004), 1–14; [author's publication list](https://jin-akiyama.com/papers_eng.html).
2. E. D. Demaine, M. L. Demaine, A. Lubiw, and J. O'Rourke, [*Examples, Counterexamples, and Enumeration Results for Foldings and Unfoldings between Polygons and Polytopes*](https://erikdemaine.org/papers/AleksTR/), Smith College Technical Report 069, 2000, §9.
3. M. Kano, M.-J. P. Ruiz, and J. Urrutia, [*Jin Akiyama: A Friend and His Mathematics*](https://doi.org/10.1007/s00373-007-0720-5), Graphs and Combinatorics 23 (2007), 1–39, §3.3.
4. A. Kravatskiy, [*The Maximum Volume Folded from a Square*](https://mathnotslop.github.io/notes/unit-square-max-volume-fold/), 2026.


## AI disclosure

**AI usage:** OpenAI Dot with GPT-6.3 Astra (Max) assisted with the proof and certificate. **AI review:** An independent OpenAI Dot review checked the gluing types, simultaneous flip argument and exact replay.
