
# Supplementary reproducibility details

## solution.md

This is a conditional asymptotic bound, not the strong conjecture. [Proof PDF](equal-differences.pdf) · [LaTeX source](equal-differences.tex) · [Exact arithmetic checks](verify-equal-differences.py).

By González-Jiménez–Xarles (2014, §4), the associated curve is \(E:y^2=x(x+1)(x+155^2)\). The 2-isogeny descent described above, with \((A,B)=(24026,24025)\) and \((A',B')=(-48052,577152576)\), bounds the two image sizes by 4 and 1. On \(E\), modulus 13 leaves only \(\{-155,-1,1,155\}\). On the isogenous curve negative classes are excluded over the reals, and moduli \(5,9,49,64,1024\) exclude every positive class except 1. The [standalone integer check](verify/verify-157.py) verifies both lists. Therefore \(E\) has rank zero. Since 155 is not a square, Corollary 12 gives only the eight trivial rational points, none from a nonconstant progression. This rules out 22 hits, with no assumption on the step. The benchmark \(24j+1\) has 21 hits in this window, so \(Q(157)=Q(157;24,1)=21\).
