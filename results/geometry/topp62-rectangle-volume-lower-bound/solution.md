# A Rectangle That Folds to Greater Volume Than the Square (2002)

**16 December 2026.** The [certified optimization proof](certified-optimization.md) gives finite rigorous enclosures to any requested accuracy, and proves the maximum is algebraic for sheets with any fixed bound on their number of corners. It does not identify the unrestricted maximizing shape. [PDF](certified-optimization.pdf).

The strongest explicit witness in this package is [a beveled hexagon](hexagon-witness.md), with a certified volume above 0.07004898979. The argument below records the original rectangle comparison.

**Theorem.** The perimeter-halving fold below of a \(1\times 5/12\) rectangle, rescaled to area one, has volume in \((0.06674101,0.06674102)\), whereas every fold of a unit square has volume \(<0.05584679310\). This is not a determination of the maximum for arbitrary convex sheets in TOPP Problem 62.

The varying-sheet question goes back to Malkevitch (2002); the perimeter-halving version is [Open Problems Project, Problem 62](https://topp.openproblem.net/p62), also recorded in Demaine and O’Rourke (2007, Open Problem 25.4).

Take the rectangle \([0,1]\times[0,h]\), corners \(A,B,C,D\) counterclockwise from the lower left, and halving poles \(X=(t,0)\), \(Y=(1-t,h)\). For \(0<2t<1\) and \(h>1-2t\), the exact arclength reflection \(s\mapsto2t-s\bmod 2(1+h)\), with \(s=0\) at \(A\), pairs the corners with
\[
 a=(2t,0),\quad b=(0,1-2t),\quad c=(1-2t,h),\quad d=(1,h-1+2t).
\]
The ten marked boundary points in order are \(A,X,a,B,d,C,Y,c,D,b\). Indices start at zero. The straight chords triangulate this rectangle into
\[
 (0,1,9),(1,2,6),(2,3,4),(2,4,6),(4,5,6),(1,6,7),(1,7,9),(7,8,9).
\]
One can check the partition by inserting the seven interior chords in boundary cyclic order; none has alternating endpoints with another, and no triple of triangle marks is on the same side. This is the L topology from the exact fixed-square proof, valid here under the displayed conditions. Across the seam the faces become \(AXB,XAY,ABD,ADY,DCY,XYC,XCB,CDB\). They form an octahedron with opposite pairs \(AC,BY,DX\). The planar half-turn exchanges \(A,C\), \(B,D\), \(X,Y\), so it suffices to match seven squared edge lengths.

Write \((P_+,P_-,U_+,U_-,W_+,W_-)=(A,C,B,D,X,Y)\). Write \(s_0=1-2t\) and \(k=h-s_0\). The squared lengths of
\(P_+U_+,P_+U_-,P_+W_+,P_+W_-,U_+U_-,W_+W_-,U_+W_+\), respectively, are
\[
 (a_0,a_1,b_0,b_1,E_a,E_b,\ell)
 =\bigl(s_0^2,\ s_0^2+k^2,\ t^2,\ h^2+(1-3t)^2,\ k^2,\ h^2+s_0^2,\ t^2+s_0^2\bigr).
\]
Set \(r_1=E_a/4,\ r_2=E_b/4,\ u=(a_1-a_0)/4,\ v=(b_1-b_0)/4,\ w=(a_0+a_1)/2-r_1,\ z=(b_0+b_1)/2-r_2\), using \(w\) here only as a metric coefficient, not a sheet width. In a spatial gauge with unknown \(x>0\) take
\[
 P_\pm=(\pm\sqrt x,0,0),\qquad U_\pm=(\pm u/\sqrt x,\pm A_1,C_1),\qquad
 W_\pm=(\pm v/\sqrt x,\pm B_1,-D_1),
\]
where \(A_1=\sqrt{r_1-u^2/x}\), \(B_1=\sqrt{r_2-v^2/x}\), \(C_1=\sqrt{w-x}\), \(D_1=\sqrt{z-x}\). The one remaining edge equation after these substitutions is
\[
 G=A_1B_1-C_1D_1-Q=0,\qquad
 Q=(r_1+r_2+w+z-2x-\ell)/2-uv/x .
\]
There is no squaring ambiguity. Define \(R=B_1/A_1,\ H=D_1/C_1,\ J=(v-Ru)/x\). The four strict facet-support tests are \(1+H\pm J>0\) and \(R(1+H)\pm HJ>0\), as seen by writing the oriented supporting planes through \(P_+\) as graphs over its transverse two coordinates; the half-turn supplies the other four. The projected equator is a trapezoid of area \((A_1+B_1)(C_1+D_1)\). Tetrahedra based on the axial segment \(P_+P_-\) and each equatorial edge fill the convex octahedron, giving
\[
 V_{\rm unit}^2= \frac{4x(A_1+B_1)^2(C_1+D_1)^2}{9h^3}.
\]
This follows by the tetrahedral determinant formula and rescaling from area \(h\) to area one. See also the published [fixed-square formulas and proof of the support tests](https://github.com/alexlegeartis/MathNotSlop/blob/4dcb9d74d4ee89d3aec4803d0c71f8089a966437/results/geometry/unit-square-max-volume-fold/solution.md).

**Exact witness.** Put \(h=5/12,t=5/14\), and \(x\in[44084910,44084913]/10^9\). The verifier bounds every radical by directed exact rational square root intervals, checks the opposite strict signs of \(G\) at the rational bracket sides, and checks positivity and consistent oriented face determinants over the entire bracket. The verifier enumerates all eight triangular faces; each supports the hull strictly, and Euler’s formula rules out additional faces. The intermediate value theorem gives an exact Euclidean realization. Congruence of the face metrics and seam matching identify it with the Alexandrov folding. The exact volume enclosure is between \(0.06674101186\) and \(0.06674101661\). Only rational arithmetic and integer square roots are needed to replay.

**Replay.** `python3 verify_rectangle.py`. The theorem only excludes the square as a solution to TOPP 62; it does not assert that this rectangle is globally optimal or even the optimal rectangle.


**AI usage.** OpenAI Dot with GPT-6.3 Astra (Max) developed the construction. **AI review.** A separate calculation verified the seam, convex realization, and volume using exact rational interval arithmetic.
