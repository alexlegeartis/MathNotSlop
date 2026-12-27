::: slopquestion
For n at least five, do arbitrarily long primitive chains of positive integer n-tuples with equal sums and sums of cubes, and no common entries, exist?
:::

::: theorem
**Theorem 1**. *For every $n\ge4$ and $k\ge2$ there are infinitely many distinct primitive families of $k$ positive integer $n$-tuples such that their sums agree, the sums of cubes agree, and all $kn$ entries are mutually distinct.*
:::

Here primitive means the greatest common divisor of all entries is one, with disjointness additionally imposed. The sources establish $n=4$ and ask for the remaining $n\ge5$; the claim concerns arbitrarily many tuples in each finite family, and infinitely many such families, not infinitely many positive integer tuples sharing one fixed integer sum. The identity $(c+z)^3+(c-z)^3=2c^3+6cz^2$ allows us to construct infinitely many positive rational tuples on one fixed sum and cube-sum level, with each coordinate function having finite fibers.

# Even lengths

For $n=2r$, $r\ge2$, take the first pair $1\pm u$ and remaining pairs $c_j\pm k_jv$ ($2\le j\le r$), with $k_j=1/(r+j)$, $c_j=(r+j)^2/(r-1)$. Then $\sum_{j=2}^r c_j k_j^2=1$. Restrict $(u,v)$ to the rational circle $u^2+v^2=1/4$, so the sums are fixed: $2+2\sum c_j$ and $2+2\sum c_j^3+3/2$. Rational points near $(0,1/2)$ are given by $$u=\frac{s}{1+s^2},\qquad v=\frac{1-s^2}{2(1+s^2)},\qquad s\in\mathbb Q.$$ At the seed all coordinates positive, the only duplication is $1\pm0$; other centers are distinct, spaced by more than two and above 2, with deviations smaller than $1/2$. Thus near the seed with $s\ne0$ the entries are internally distinct. Each specified entry fixes $u$ or $v$ and hence excludes finitely many points of the circle.

# Odd lengths

For $n=2r+3$, $r\ge1$, use the triple $1+t,2+t,3-2t$ and pairs $d_j\pm l_ju$ ($1\le j\le r$), where $l_j=1/(r+j)$, $d_j=(r+j)^2/r$. Again $\sum d_jl_j^2=1$. The triple has sum 6 and cube sum $36-39t+45t^2-6t^3$. Thus $$u^2=t^3-\tfrac{15}{2}t^2+\tfrac{13}{2}t+\tfrac14$$ ensures the total sum and cube sum are constant. At $(t,u)=(0,1/2)$ the triple is $(1,2,3)$, while the pair centers are at least 4, spaced by more than two, and deviations less than $1/2$. All entries remain positive and distinct near this seed. Set $X=4t-10$ and $Y=8u$. The curve becomes $$E:\quad Y^2=X^3-196X-944.$$ Its discriminant is $96919552\ne0$. The seed is $P=(-10,4)$. Chord-tangent addition gives $2P=(189,-2591)$ (doubling slope 13). The slope from $P$ to $2P$ is $-2595/199$, so the $X$-coordinate of $3P$ is $-354554/39601$, nonintegral. By Nagell--Lutz, $P$ is not torsion. The real projective elliptic curve is a compact topological group; a convergent subsequence of distinct multiples has differences approaching the identity, with infinitely many distinct differences (none zero). Translating by $P$ gives infinitely many rational points approaching $P$. They correspond to positive, internally distinct tuples. Each specified entry fixes one of $t,u$, hence at most three points of the nonsingular curve.

# Primitive integer chains

In either parity choose rational tuples successively, avoiding the finitely many entries previously selected, which excludes only finitely many points. We obtain infinitely many tuples with mutually distinct entries and fixed rational total $A_n>0$ and cube total. Select any $k$ of them, clear all denominators by a single factor and divide by the greatest common divisor of the resulting integers. Equalities and distinctness survive a positive common scaling. Fix $k-1$ tuples and vary the last one: if two resulting primitive families coincided, their common integer total (equal to the scaling factor times $A_n$) would force identical scaling factors, and hence identical original rational families. Thus infinitely many distinct primitive families result. This proves the claimed scope.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the fixed-level rational families and explicit odd-length elliptic curve construction. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the parity constructions, elliptic arithmetic, finite-fiber disjointness and the primitive scaling argument.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
