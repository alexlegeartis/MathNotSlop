# Non-universality of sublevel densities below the Frobenius number

Original: Josh Cooper, Western Number Theory problem session 2002, Problem 002:23, p.9, https://westcoastnumbertheory.org/wp-content/uploads/2018/02/wcnt-problems-2002.pdf#page=9. For distinct positive integers a_1,…,a_n with no common factor, let S be the set of positive integers expressible as a nonnegative integer linear combination of the a_i, and let F denote the largest positive integer not in S. For fixed 0<β<1, does |S∩[0,βF]|/F have a limit as all generators tend to infinity? The source remarks that for n=2 it is β²/2 and identifies the same value in two particular n>2 regimes, hence any universal limit must equal β²/2. We disprove existence for every fixed n≥3 and every 0<β<1, even for minimal generator families (pairwise coprimality is not assumed in the source).

**Theorem.** For every n≥3 and 0<β<1, there are two sequences of n-generator numerical semigroups with minimal generators tending to infinity whose normalized sublevel counts converge to distinct limits. Along consecutive-generator families the limit is β²/2. Along geometric-generator families the limit is E[(β−(U_1+…+U_{n−1})/(n−1))_+], for independent uniform [0,1] variables U_i, strictly less than β²/2.

**Proof.** Put d=n−1. For the consecutive family m,m+1,…,m+d, all sums of exactly t generators form precisely the integer interval [tm,t(m+d)]. Put t_0=ceil((m−1)/d). From t≥t_0 these intervals overlap or touch without missing an integer between them, since td≥m−1. For t=t_0−1, the inequality td<m−1 shows that t_0 m−1 is not represented by this or any earlier interval. Thus F=t_0 m−1=m²/d+O(m). For fixed β<1 put T=floor(βF/m)=β m/d+O(1). For sufficiently large m we have T<t_0. All intervals for t≤T are disjoint, and the intervals through t=T−1 lie entirely below βF (their endpoints are below Tm). The last interval contributes at most Td+1=O(m); ignoring zero changes the count by one. Therefore
\[
 |S\cap[0,\beta F]|=\sum_{t=1}^{T-1}(td+1)+O(m)
 =\beta^2m^2/(2d)+O(m)
\]
and the limit is β²/2.

For the geometric family, take a_j=m^{d-j}(m+1)^j, j=0,…,d, m≥2. The collective gcd is one as the extreme generators m^d,(m+1)^d are coprime. The relation m a_j=(m+1)a_{j−1} permits reduction of every nonnegative combination to
\[
 x a_0+\sum_{j=1}^d y_j a_j,\qquad x\ge0,\quad 0\le y_j<m.
\]
The bounded digit vectors y=(y_1,…,y_d) map bijectively to the residues modulo a_0=m^d. Indeed if two bounded sums are congruent modulo m^d, reduction modulo m gives equality in their highest digit y_d (since a_d≡1 modm). Subtract this digit contribution, divide by m, and repeat to get equality in all digits. There are exactly m^d vectors, so injectivity implies bijectivity. Thus the representation displayed is unique, and in the residue represented by w_y=Σ y_j a_j the least nonnegative represented integer is w_y. The largest missing integer in that residue is w_y−a_0 (negative values make no contribution to the maximum). Consequently
\[
 F=(m-1)\sum_{j=1}^d a_j-a_0
 =d m^{d+1}+O_d(m^d).
\]
Each residue contributes \max(0,1+floor((βF−w_y)/a_0)) nonnegative represented integers through βF. The discrepancy from (βF−w_y)_+/a_0 is at most 1, so with an O(m^d) aggregate error, and ignoring zero,
\[
 \frac{|S\cap[0,\beta F]|}{F}
 =\frac{1}{F}\sum_{0\le y_j<m}\frac{(\beta F-\sum y_j a_j)_+}{a_0}+O(m^d/F).
\]
Since a_j/m^d→1 and F/m^{d+1}→d, the summands after division by m converge uniformly on the grid y/m to (dβ−Σ u_j)_+. The Riemann sum therefore tends to
\[
 \frac1d \int_{[0,1]^d}(d\beta-\sum_j u_j)_+\,du
 =\mathbb E[(\beta-\bar U)_+].
\]
The convex hinge f(t)=(β−t)_+ satisfies f(\bar U)≤d^{-1}Σ f(U_j), with strict inequality whenever at least one U_i<β and another U_j>β (and not all U_i on the same side). This event has positive probability for d≥2 and 0<β<1. Hence the limit is strictly below E[(β-U)_+]=β²/2.

Both sets of generators are minimal for sufficiently large m: each family is distinct, and its maximum is strictly less than twice the minimum, so no generator is a nonnegative combination of the others. All tend to infinity. This completes the disproof for every n≥3, every interior β. In the smallest case d=2 the second limit is (2/3)β³ for β≤1/2, and β−1/2+(2/3)(1−β)³ for β≥1/2 (integrate over the triangular region or use symmetry).

**Prior and scope.** The consecutive-generator case is already identified in the original problem collection, attributed there to Seva Lev; we give a short direct proof. Numerical semigroups on geometric and compound sequences have classical explicit Frobenius and Apéry formulas, e.g. Kiers, O'Neill and Ponomarenko, *Numerical Semigroups on Compound Sequences*, arXiv:1503.05993; Communications in Algebra (2016), DOI10.1080/00927872.2015.1087013. Our normal form repeats the relevant elementary structure, while the asymptotic sublevel profile and its strict separation answer Cooper's question. A 2025 paper on equidistribution of geometric semigroup gaps concerns residue classes rather than the normalized sublevel distribution. No new Frobenius formula, n=2 result, or pairwise-coprime version is claimed; original assumptions are collective gcd and distinct generators. Contemporary exact checks in MathNotSlop, full Left to Solve (91,422 entries), EulerSolve, aiXiv, ProbXiv and indexed literature did not identify a prior equivalent resolution. Arnold's weak typical average conjectures are distinct and were studied/refuted for three generators by Fel (2005), arXiv:math/0512637. Independent root-agent mathematical review verified the exact source and proof; no human or Lean verification is asserted. No prize.