# A Volume Bound for Folds of the Regular Heptagon (2007)

Alexey Kravatskiy · 16 December 2026  
Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems  
Posted by Alexey Kravatskiy · Assisted by OpenAI Dot

**Theorem.** Every convex Alexandrov perimeter gluing of a unit-area regular heptagon has volume \(<0.033\), less than the volume of the best square fold. We do not claim the exact maximum for the heptagon.

## The candidate planar net

The only gluing tree is a path: three heptagon corner angles total more than \(2\pi\). In side-length boundary arclength units \(s\pmod7\), the representative quotient is \(s\sim2t-s\), \(0\le t\le1/4\), by rotation, reflection and interchange of the two ends. The \(t=0\) fold is flat by the original polygon symmetry.

Name the corner classes \(0,\ldots,6\) and the fixed gluing points \(7,8\). Write \(j^+,j^-\) for the two sheet representatives \(s=t+r_j,t-r_j\), where
\[
 (r_0,\ldots,r_8)=(t,1-t,2-t,3-t,3+t,2+t,1+t,0,7/2).
\]
At a pole, the two representatives coincide. For \(0<t\le1/4\), starting at the original corner 0, the boundary order is
\[
 0^-,\,7,\,0^+,\,1^+,\,6^+,\,2^+,\,5^+,\,3^+,\,4^+,\,8,\,
 4^-,\,3^-,\,5^-,\,2^-,\,6^-,\,1^- .
\]
The oriented face list in folded labels is
\[
 016,\ 071,\ 064,\ 048,\ 087,\ 132,\ 126,\ 173,\ 235,\ 256,\
 345,\ 384,\ 378,\ 465 .
\]
Every edge is a direct chord: use the two minus representatives for \(12,13,23\); the minus representative of the lower-numbered endpoint and plus of the other for \(17,37,38\); and both plus representatives for all other edges. A chord along a boundary interval represents its two identified seam occurrences.

The generator verifies symbolically the cyclic boundary order for \(0<t\le1/4\) (the gaps are affine with nonnegative values at 0 and positive values at \(1/4\)). It checks that the chords cut the original sheet into 14 nondegenerate triangles and that their label sets give the listed faces. For this check one can insert the chords successively in the cyclic boundary polygon: each interior chord splits exactly one current polygon; the boundary-interval edges match the stated gluing. A purported planar triangle cannot degenerate at positive \(t\) unless all three representatives lie on one side; the generator checks that they do not. This verifies the *intrinsic* net without relying on a closest-chord graph or numerical geometry. It remains to realize its triangles as the boundary of a convex hull.

## Exact polynomial reconstruction at every parameter

Use circumradius one. Set \(c=\cos(2\pi/7)\), \(g=1-c^2>0\), and write spatial coordinates as triples in the diagonal metric \(\operatorname{diag}(1,g,g)\); multiplying each of the last two coordinates by \(\sqrt g\) gives actual Euclidean coordinates. Work over the cubic field \(\mathbb Q(c)\), \(8c^3+4c^2-4c-1=0\), with its unique positive root. Every prescribed squared edge length has the form \(L_e(t)=\ell_{e,0}+\ell_{e,1}t+\ell_{e,2}t^2\). These expressions are obtained by linear interpolation along the original circumradius-one sides, with vertical coordinate divided by \(\sin(2\pi/7)\). The root field and all coefficients are handled exactly.

Fix \(p_7=0\), put \(p_8\) on the positive first axis, and put \(p_3\) in the first two coordinate directions with positive second coordinate. There are 21 free coordinates. Let \(p(t)=p^0+t h\), where \(p^0\) is the exactly flat half-heptagon in that gauge. In detail, for \(j=0,\ldots,6\) use \(j'=\min(j,7-j)\) and set
\[
 p_j^0=(1-\cos(2\pi j'/7),\ \sin(2\pi j'/7)/\sin(2\pi/7),\ 0),\quad
 p_7^0=0,\quad p_8^0=(1+\cos(\pi/7),0,0).
\]
The generator checks \(L_e(0)=|\Delta p_e^0|_g^2\). For \(t>0\) the length equations are therefore equivalent to
\[
  A_e h-\ell_{e,1}
     +t\big(|\Delta h_e|_g^2-\ell_{e,2}\big)=0,
  \qquad A_e h=2\langle\Delta p_e^0,\Delta h_e\rangle_g .
\]
The matrix \(A\) has exact rank 15. Choose the 15 independent rows listed by the generator. For each of the other six rows subtract its exact linear combination of independent rows, check that the constant \(\ell_{e,1}\) cancels as well, and divide the resulting equation by \(t\). The final polynomial system \(F(t,h)=0\) thus has 15 rows linear in \(t\) and six independent of \(t\), with degree at most two in \(h\). It is equivalent to all 21 original length equations for positive \(t\), but smooth and well conditioned on the tracked branch even at \(t=0\).

## Certificate over the entire interval

The checker is run locally; no generated table or network access is needed.

    python3 generate_heptagon_tables.py | node verify_heptagon.js

The generator needs SymPy. It constructs the polynomial data (including all support and volume determinants), verifies all exact row operations and incidence, and checks the length identities for the reflection at the right endpoint. The JavaScript checker takes the generated data, and uses 100-bit fixed-point directed-rounded interval arithmetic. The positive cubic root is enclosed by its exact integer polynomial. Binary64 is used only to propose a center, an approximate inverse, and candidate box widths; it decides no successful check.

On each proposed closed \(t\)-interval \(T\) of midpoint \(m\), let \(h_*\) be the candidate center and \(U\) the candidate box. For a dyadic approximate inverse \(C\), the checker encloses the derivative of \(h\mapsto h-CF(t,h)\) on \(T\times U\) by
\[
  E=I-C\,F_h(T,U).
\]
It checks \(\|E\|_\infty<1\) and
\[
  h_*-CF(m,h_*)-CF_t(h_*)(T-m)+E(U-h_*)
  \ \subset\ \operatorname{int}(U).
\]
Here \(F\) is affine in \(t\). The first inequality implies \(C\) is invertible (apply it at any point of the Cartesian box). Thus the contraction has exactly one \(F(t,h)=0\) root in \(U\) for every \(t\in T\). The inverse function theorem gives \(h'(t)= -F_h(t,h(t))^{-1}F_t(h(t))\). To enclose this derivative, take the proposed vector \(w_*\) and bound the fixed point of \(w\mapsto w-C(F_hw+F_t)\) using the same matrix norm:
\[
 \|h'-w_*\|_\infty\le
 \|(E-I)w_*-CF_t\|_\infty/(1-\|E\|_\infty).
\]
The midpoint root similarly satisfies \(\|h(m)-h_*\|_\infty\le\|CF(m,h_*)\|_\infty/(1-\|E\|_\infty)\). Both are mean-value bounds on a rigorously enclosed branch, not bounds from samples.

For every oriented triangle \(ijk\) in the net, and every unused vertex \(\ell\), check the positive orientation of \((i,j,k,\ell)\). In our gauged coordinates these determinants have an explicit factor \(gt\), and the generator cancels one further factor \(t\) wherever its whole constant polynomial vanishes. For \(t>0\) this does not affect signs. The checker either verifies the normalized determinant directly on \(T\times U\), or uses the midpoint enclosure and its rigorously enclosed derivative along the branch. If all signs are positive the 14 triangles are precisely the supporting triangular facets: there are nine vertices and a convex hull with nine vertices has at most 14 facets by Euler. Their triangles realize the stated intrinsic net. The unique Alexandrov realization is therefore this hull.

The checker also encloses the signed facet determinant sum for volume on each whole box. With the gauge and coordinates just described, it restores the factor \(gt\), and proves \(|6V_{\rm raw}|<882/1000\), where the subscript refers to circumradius one. As \(S=(7/2)\sin(2\pi/7)\), the interval comparison \((147/1000)^4<(33/1000)^4(S^2)^3\) proves \(V_{\rm raw}/S^{3/2}<0.033\). The largest outward volume upper enclosure in the run was approximately \(0.146204\) before normalizing, below the explicit \(0.147\) certificate.

The ordinary range is covered by adaptive certified bisection from \(0\) to \(1/4-2^{-14}\). In the replay this required 165 certified closed cells (164 bisections, depth at most 11). The missing terminal cell is certified using the following exact endpoint, including its six determinant signs via derivatives.

## Reflection endpoint

At \(t=1/4\) the flattened facet groups are \(0465,\ 1738,\ 0487\), each comprising two adjacent triangles. The exact endpoint realization has a reflection fixing 2 and interchanging the four pairs
\[
 A=(0,4),\quad B=(1,3),\quad C=(5,6),\quad D=(7,8).
\]
Place the two members of each pair at heights \(\pm h_P\) over its planar pair center, with signed first-member heights \(h_A,h_B,h_D>0,\ h_C<0\) and \(h_P^2=L_{P^+P^-}/4\). Every edge between two different pairs prescribes their planar squared distance:
\[
 \ell(P,Q)^2=L_{P^\sigma Q^\tau}-h_P^2-h_Q^2+2\sigma\tau h_Ph_Q.
\]
When both parity types occur, their edge-length-square difference must be \(4h_Ph_Q\); the generator checks its square in the cubic field and the checker certifies its sign. The two prescribed distances from the fixed vertex to each of \(B,C\) agree by the same exact reconstruction of the lengths.

The known planar center distances are \(AB,AC,AD,BC,BD,2B,2C\). Place \(B\) at the planar origin and \(C\) on the positive first axis. Triangle \(ABC\) puts \(A\) on its positive second side; triangle \(2BC\) puts 2 on the negative side. Triangle \(ABD\) puts \(D\) on the positive side of the oriented \(BA\) line. Each is reconstructed by its projection onto the appropriate base and a strictly positive square root for its height. The interval checker verifies the square-root arguments and expresses these exact Euclidean points in the normalized \(7,8,3\) gauge. The endpoint belongs to the validated \(U\) box for the closed terminal cell. In particular this construction identifies the very same exact branch there.

Each of the three indicated quadruples consists of two reflected pairs, so its four points are coplanar (the pair segments are parallel). Their six normalized orientation tests therefore vanish exactly at \(1/4\). On the entire terminal cell the checker proves all six \(t\)-derivatives strictly negative and all other ordinary tests positive; thus those six signs are strict on the immediate left, with equality only at the endpoint. The endpoint is the convex limit of the certified folds, and its triangulated metric still matches the sheet. The uniform strict volume bound holds on this final cell too. At the other end \(t=0\) the volume is zero. These intervals exhaust all regular heptagon gluings.


## References

1. J. Akiyama and G. Nakamura, *Foldings of Regular Polygons to Convex Polyhedra III: Regular Hexagons and Regular \(n\)-gons, \(n\ge7\)*, Thai Journal of Mathematics 2 (2004), 1–14; [author's publication list](https://jin-akiyama.com/papers_eng.html).
2. E. D. Demaine, M. L. Demaine, A. Lubiw, and J. O'Rourke, [*Examples, Counterexamples, and Enumeration Results for Foldings and Unfoldings between Polygons and Polytopes*](https://erikdemaine.org/papers/AleksTR/), Smith College Technical Report 069, 2000, §9.
3. M. Kano, M.-J. P. Ruiz, and J. Urrutia, [*Jin Akiyama: A Friend and His Mathematics*](https://doi.org/10.1007/s00373-007-0720-5), Graphs and Combinatorics 23 (2007), 1–39, §3.3.
4. A. Kravatskiy, [*The Maximum Volume Folded from a Square*](https://mathnotslop.github.io/notes/unit-square-max-volume-fold/), 2026.


## AI disclosure

**AI usage:** OpenAI Dot with GPT-6.3 Astra (Max) assisted with the argument and certificate. **AI review:** An independent OpenAI Dot review checked the exact replay, gluing families, and the reflection endpoint.
