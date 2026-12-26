# Norm-additive maps on arbitrary semigroups

**Original question (2003).** [Tabor, p. 210](https://publi.math.unideb.hu/paper/837/download/10_5486_PMD_2003_2725.pdf#page=6) asks whether the group assumption is needed in Theorem 1.

**Theorem.** For any associative semigroup \(G\), any real or complex Banach space \(X\), and any surjection \(f:G\to X\) with
\[
 |\|f(ab)\|-\|f(a)+f(b)\||\le\varepsilon,
\]
one has \(\|f(ab)-f(a)-f(b)\|\le11\varepsilon\).

**Proof.** Choose \(c\) with \(f(c)=-f(a)\). Then \(\|f(ca)\|,\|f(ac)\|\le\varepsilon\), and associativity gives
\[
 \|f(az)-f(a)\|\le\|f((ca)z)\|+\varepsilon\le\|f(z)\|+3\varepsilon.
\]
Likewise \(\|f(za)-f(a)\|\le\|f(z)\|+3\varepsilon\).

For fixed \(b\) and any \(a,a'\) choose \(d\) with \(f(d)=-f(a'b)\). Then \(\|f(a')+f(bd)\|\le2\varepsilon\). Compare \(\|f(ab)-f(a'b)\|\), \(\|f(abd)\|\), \(\|f(a)+f(bd)\|\), and \(\|f(a)-f(a')\|\). Successive errors are at most \(\varepsilon,\varepsilon,2\varepsilon\). Thus every section \(s:X\to G\) of \(f\) defines a \(4\varepsilon\)-nearisometry \(F_b(x)=f(s(x)b)\). Moreover \(\|F_b(x)-x\|\le\|f(b)\|+3\varepsilon\), so \(g_b=F_b-F_b(0)\) is nearsurjective and fixes 0.

By [Šemrl–Väisälä, Theorem 3.5](https://arxiv.org/pdf/math/0112294#page=11), \(g_b\) lies within \(8\varepsilon\) of a linear isometry \(U\). Because \(g_b\) is uniformly close to the identity, linearity forces \(U=I\). Finally the left-shift estimate with \(s(0)\) gives \(\|F_b(0)-f(b)\|\le3\varepsilon\). Choosing \(s(f(a))=a\) for the particular input under consideration yields the result by the triangle inequality. This also handles \(\varepsilon=0\).

The theorem supplies the full extension requested in Tabor's question, with 11 in place of 13. It does not claim optimality of the constant or a nearby exact homomorphism on a general nonamenable semigroup.
