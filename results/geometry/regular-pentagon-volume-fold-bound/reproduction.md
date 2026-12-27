
# Supplementary reproducibility details

## body.tex

case, all divided by 6. The code in \url{verify_pentagon_bounds.py}

\href{verify_pentagon_bounds.py}{exact volume checker} gives \(<0.054\)

The standalone \href{verify_pentagon_coverage.js}{Node.js verifier}

the appendix, using the supplied \href{verify_pentagon_flip.py}{exact

\href{verify_pentagon_endpoints.py}{endpoint checker} regenerates these

The exact replay is \url{verify_pentagon_flip.py}. All numerical

## solution.md

[Node.js verifier](verify_pentagon_coverage.js)

where \(a_i=L_{0i},b_i=L_{2i}\). This is a concave quadratic in \(x\), with coefficient \(-L_{ij}/4<0\). Its maximum over the entire real line is exact by completing the square, independently for each tetra. Thus the candidate volume is bounded by the sum of the square roots of these individual maxima, plus the ear contribution in the small case, all divided by 6. The code in [verify_pentagon_bounds.py](verify_pentagon_bounds.py) evaluates the resulting one-variable expressions using 2048 closed rational subintervals, outward \(\sqrt5\) and square-root enclosures, and exact losses. It proves a circumradius-one bound \(<0.196\) for both, which implies the stated unit-area bound \(<0.054\). The widest computed interval upper ends were approximately \(0.186282\) and \(0.193090\) before renormalization. This is strict even if an isolated hull is a limit of either net.

Sections 1–3 classify all gluings, compute the two branched cases, and supply the edge squares \(L_{ij}(t)\) of the two path candidates. Its [exact volume checker](verify_pentagon_bounds.py) gives \(<0.054\) as soon as one of the two candidates is certified convex for each path parameter. The task here is to prove that exhaustive realization.

The standalone [Node.js verifier](verify_pentagon_coverage.js) implements the following certified step. Given a closed parameter interval \(T\) with midpoint \(m\), it proposes a larger closed interval \(U\) for \(u\). The proposal can be made in binary64, but is then tested as an exact dyadic interval. Every decision below uses fixed-scale, directed-rounded integer interval arithmetic with 100 binary places. Polynomial coefficients are generated exactly using pairs of rationals in \(\mathbb Q(\sqrt5)\) with common denominator \(2^{64}\), checked before conversion. The \(\sqrt5\) enclosure and all other square root enclosures use integer square roots.

On each box the verifier also checks inclusion of the exact anchor in the chart rectangle. This ensures the zeros refer to the branch selected by the unique root in the box, rather than another solution. The middle anchor is the \(t_c\) reconstructed in the appendix, using the supplied [exact isolator and geometry](verify_pentagon_flip.py); its \(x\)-coordinate is \(x_0-\frac12(5+7\sqrt5)t_c+(8\sqrt5-10)t_c^2\). The exact switch coordinates match the signs chosen in our chart, not a reflected ear: the support test \(0542>0\) makes \((p_2-p_4)\times(p_5-p_4)\cdot(p_0-p_4)<0\). The certified flat relation \(p_1=p_4+2(p_5-p_0)\) therefore puts \(p_1\) on the positive normal side used in Section 5. In the large-ring chart, the radial component of \(p_1\) is the positive combination \(v_4+2v_5\) of the (actual, unnormalized) radial vectors. It lies strictly in the positive angular gap from 5 to 4 (of width \(<\pi\)), so inserting 1 splits that gap into two positive increments, preserving exact closure and the same anchored hull. The verifier recursively covers the two ordinary closed intervals between the exceptional boxes, starting from their exact rational endpoints and bisecting each rejected interval with a strict depth cap. An accepted interval is never extrapolated. At overlaps, Alexandrov uniqueness identifies the resulting convex fold; the calculations need not globally follow or isolate nonconvex roots.

With \(z_j=x+a_j-b_j\), the three vectors \(p_3-p_0,\ p_6-p_5,\ p_1-p_2\) are parallel. This proves coplanarity in both listed hinge quadrilaterals. The [endpoint checker](verify_pentagon_endpoints.py) regenerates these identities algebraically. The \(t=1/4\) and \(t=t_c\) realizations also follow as the limits of the supported, nondegenerate triangulated boundaries on the incoming intervals.

The exact replay is [verify_pentagon_flip.py](verify_pentagon_flip.py). All numerical approximations in its printout are informational. The global continuation is verified in Section 6.
