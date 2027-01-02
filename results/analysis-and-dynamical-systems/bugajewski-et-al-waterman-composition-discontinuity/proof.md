# Automatic continuity fails in logarithmic Waterman variation (2017)

Note 1470. Alexey Kravatskiy. First published 25 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

We prove that a single increasing bi-Lipschitz real homeomorphism induces a discontinuous autonomous composition operator on every logarithmic Waterman space with weights \(\lambda_n=(\log(n+1))^\alpha\), \(\alpha>0\). This answers the same-space automatic continuity question of Bugajewski, Czudek, Gulgowski and Sadowski (2017) negatively. Discontinuity occurs at a continuous path; we also prove a pointwise continuity criterion for vanishing shifted variation.

Bugajewski, Czudek, Gulgowski and Sadowski ([Bugajewski et al., §1, PDF p. 2](https://d-nb.info/1137598638/34#page=2)) ask whether an autonomous superposition operator acting on a single space of functions of bounded Waterman variation must be norm continuous. We construct \(h\) such that \(C_h(f)=h\circ f\) acts but is discontinuous in every logarithmic Waterman space. The path has substantial weighted grid variation at arbitrarily fine scales and almost all traversals lie near a common compact null set. Different slopes on neighboring spatial layers allow a tiny translate to change most increments at once.

Use reciprocal weights \(w_i=1/\lambda_{i+1}\) for \(i\ge0\). Thus \(w_i>0\), \(w_i\) is nonincreasing, and its sum diverges. For functions on \([0,1]\), let \(V_w(f)\) be the supremum of
\[
  \sum_{i<N} w_i |f(b_i)-f(a_i)|
\]
over arbitrary ordered finite interval families in \([0,1]\) with pairwise disjoint interiors, and set \(N_w(f)=|f(0)|+V_w(f)\). Degenerate intervals contribute zero. This is the norm of ([Bugajewski et al., Definitions 1–2](https://d-nb.info/1137598638/34#page=3)); closed intervals with disjoint interiors meet in at most one point. Finite variation means that this set of sums is bounded above. In particular every family is allowed in any order; estimates on chronological grids suffice for lower bounds but not upper bounds. For total real functions these tests depend only on restrictions to \([0,1]\) and define a pseudometric; the interval restrictions themselves carry the stated norm metric. Every interval function admits an extension. We use sequential continuity, equivalent to continuity in the indicated norm metric.

**Theorem 1.** There is an increasing homeomorphism \(h:\mathbb R\to\mathbb R\) with all secant slopes in \([1,2]\) such that, for each \(\alpha>0\), composition by \(h\) acts on the Waterman space with reciprocal weights \(w_i=(\log(i+2))^{-\alpha}\) and is discontinuous there at some continuous path. 

## The critical path

For \(\alpha>0\) put \(w_i=(\log(i+2))^{-\alpha}\). The sequence is positive and decreasing to zero. Since \((\log x)^\alpha=o(x)\) as \(x\to\infty\), eventually \(w_i\ge1/(i+2)\); hence the sum diverges.

Mark levels \(2^{m^2}\), \(m\ge1\). Given \(T(n)=\alpha\log(n+1)/\log2\), choose the \(n\)-th branch count to be 4 if the level is marked or if the previous count \(k(n-1)\) of 4's is below \(T(n)\), and 2 otherwise. Then \(k(n)=T(n)+O_\alpha(1)\). Here is a useful exact justification. Consecutive target increments eventually lie in \([0,1]\), while successive sufficiently large marked targets differ by at least 1, since the logarithmic gap tends to infinity. A lower bound \(k(n)\ge T(n)-C\) propagates: if the target is exceeded there is no deficit, and otherwise the count increases by one, at least the increment of the target. For the upper bound keep both \(k(n)\le T(n)+C\) and, for every future marked \(j>n\), \(k(n)+1\le T(j)+C\). Choose \(C\ge2\) large enough for the finite initial range; target gaps guarantee the future-mark invariant after a forced increase. An unforced increase occurs only while below the next target and leaves at most unit excess, which also satisfies the future-mark invariant. A step without increase preserves both bounds. This proves bounded error without floor or rounding conventions.

Write \(r_n=2^{-n}\), \(P_n=\prod_{i=1}^n M_i=2^{n+k(n)}\), where \(M_i\in\{2,4\}\). Hence \(P_nr_n=2^{k(n)}\asymp_\alpha(n+1)^\alpha\), and \(2^n\le P_n\le 4^n\). In particular
\[
  c_\alpha\le P_nr_n(\log(P_n+2))^{-\alpha}.\tag{1}
\]
for a constant \(c_\alpha>0\) valid at every level; the opposite bound follows just as directly from the lower bound on \(P_n\). The choice of the number of 4-steps is what makes the logarithmic weight precisely cancel the total traversal length.

Start with the traversal from 0 to 1. A parent ascending traversal with binary endpoints \(a,b=a+1\) (in units of \(r_n\)) is replaced, in units of \(r_{n+1}\), by the walks \(2a,2a+1,2b\) or \(2a,2a+1,2a,2a+1,2b\). Reverse the relevant walk for a descending parent. Each of the \(P_n\) parent time intervals has \(M_{n+1}\) equally spaced child intervals. These finite recursions give compatible grid values \(v_{n,i}\in\{0,r_n,\ldots,1\}\), with \(|v_{n,i+1}-v_{n,i}|=r_n\). A child is confined to its parent spatial cell. For an exact limit construction, take the left sample \(v_{n,\lfloor P_nt\rfloor}\), including the final grid endpoint at \(t=1\). Consecutive samples differ by at most \(r_n\); the geometric tail shows convergence with error at most \(2r_n\) from the level-\(n\) sample. Refinement preserves every earlier grid value, so the limit \(x_\alpha\) has all of these endpoint values. If \(0\le s\le t\le1\) and \(t-s\le1/P_n\), the two sample indices differ by at most one. Therefore
\[
  |x_\alpha(t)-x_\alpha(s)|\le5r_n.
\]
Since \(r_n\to0\), this proves continuity; the estimate does not require the step samples themselves to be continuous.

For \(d=t-s>0\) choose the first level whose time mesh is smaller than \(d\), so \(P_{n+1}^{-1}<d\le P_n^{-1}\). Then \(P_n^{-1}<4d\) and \(\log(e/d)\ge(n+1)\log2\). The bounds on \(P_nr_n\) give
\[
  |x_\alpha(t)-x_\alpha(s)|\le C_\alpha d\log(e/d)^\alpha.
\]
To see that this controls *all* interval families, let \(d=b_i-a_i>0\), \(X=i+2\ge2\). If \(dX^4\ge1\), then \(\log(e/d)\le(4+1/\log2)\log X\) and the weighted contribution is bounded by a constant times \(d\). Otherwise the inequality \(\log t\le t^{1/(2\alpha)}/(1/(2\alpha))\) at \(t=e/d\) gives \(d\log(e/d)^\alpha\le C\sqrt d\le C X^{-2}\); also \(w_i\le(\log2)^{-\alpha}\). Thus the weighted contribution is bounded uniformly by \(K_\alpha(d+X^{-2})\). On ordering the nondegenerate intervals, each ends no later than its successor starts, so every family has total interval length at most one, and \(\sum_{i\ge0}(i+2)^{-2}<\infty\), proving finite \(V_w(x_\alpha)\).

## A common compact null set

Let \(K_n\) count marked levels through \(n\). This tends to infinity because every \(2^{m^2}\) is marked. For a binary cell indexed by \(0\le q<2^n\), write \(Z_n(q)\) and \(O_n(q)\) for its counts of marked zero and one digits, so \(Z_n+O_n=K_n\). The lower half has multiplicity \(M-1\) and the upper half has multiplicity 1 for either orientation. If \(A_n(F)\) is the average of \(F(q)\) over the actual \(P_n\) chronological traversals, with \(q\) their spatial cell indices, then
\[
 A_{n+1}(F)=A_n\left(q\mapsto\frac{(M_{n+1}-1)F(2q)+F(2q+1)}{M_{n+1}}\right).
\]
In particular \(A_{n+1}(q\mapsto F(\lfloor q/2\rfloor))=A_n(F)\). If all steps are binary, \(A_n\) is the uniform average over the \(2^n\) cells.

This identity supplies finite exponential estimates without a product-space measure or an endpoint convention. Put \(z=33/32\),
\[
 c_B=\frac{(3+z^8)/4}{z^3}<1,\qquad
 c_U=\frac{1+z^8}{2z^5}<1.
\]
Both are positive (the displayed strict inequalities are rational computations). At marked steps \(M=4\), so the traversal average of \(z^{8O_n}\) is \(((3+z^8)/4)^{K_n}\), by induction; unmarked steps leave the statistic unchanged. Consequently the proportion with \(8Z_n<5K_n\) is at most \(c_B^{K_n}\), since such cells satisfy \(8O_n>3K_n\). For the uniform average of cells use \(z^{8Z_n}\) to bound the proportion with \(8Z_n\ge5K_n\) by \(c_U^{K_n}\).

Choose \(m_0\ge1\) such that \(c_B^{m_0}/(1-c_B)<1/100\). A cell is safe if every prefix of length \(\ell\le n\) whose marked count satisfies \(K_\ell\ge m_0\) has at least \(5K_\ell/8\) marked zeros. For any branch sequence using 4 at every marked level, the fraction of unsafe traversals is at most \(\sum_{k\ge m_0}c_B^k\): upon refining, previously unsafe traversals retain their total normalized weight, a new failure can occur only at a marked level, and the newly failing fraction is then at most \(c_B^{K_n}\). Thus at every level at least \(99/100\) of all traversals are safe. The same \(m_0\) works for all \(\alpha\).

Take the intersection \(E\) of the finite closed covers consisting of the safe dyadic spatial cells \([qr_n,(q+1)r_n]\). The covers are nested by prefix restriction, closed and contained in \([0,1]\), so \(E\) is compact. Once \(K_n\ge m_0\), the total length of its level-\(n\) cover is at most \(c_U^{K_n}\to0\); hence \(E\) is Lebesgue null. Moreover the left endpoint of every safe cell with \(K_n\ge m_0\) belongs to \(E\): repeatedly appending a zero preserves safety, and the left endpoint of these nested zero extensions is unchanged. This argument avoids invoking nonatomicity at binary endpoints.

## One generator for all exponents

Write \(|A|\) for Lebesgue measure of a measurable set. Let \(U(a)=\{v:\operatorname{dist}(v,E)\le a\}\). For compact null \(E\), \(U(a)\) is closed and its measure tends to zero as \(a\downarrow0\). Inductively choose alternating positive radii, starting at \(a_0=1\). At stage \(j\ge0\) first set
\[
 \epsilon_j=\min(a_j/4,1/(j+1)).
\]
Choose an odd radius \(b_j<a_j\) with \(|U(b_j)|<\epsilon_j/100\), then choose \(n_j\) so \(K_{n_j}\ge m_0\) and \(r=r_{n_j}<\min(b_j,\epsilon_j/2)\). Finally choose \(a_{j+1}<b_j\) with \(|U(a_{j+1})|<r/100\). Write \(U_{2j}=U(a_j)\), \(U_{2j+1}=U(b_j)\); these sets are decreasing, and the construction is independent of \(\alpha\). No monotonicity of the selected levels is needed. Let \(S=\bigcup_j(U_{2j+1}\setminus U_{2j+2})\) and
\[
 h(v)=v+\int_0^v1_S(u)\,du.
\]
For \(x\le y\), \(h(y)-h(x)=y-x+|(x,y]\cap S|\). It lies between \(y-x\) and \(2(y-x)\). Therefore \(h\) is strictly increasing, continuous with continuous inverse on its range, and unbounded in both directions, hence onto \(\mathbb R\). In particular \(V_w(h\circ f)\le2V_w(f)\).

Fix \(\alpha,j\), and consider the chronological traversals at level \(n_j\). Write \(I=(a,a+r]\) for a traversal's spatial interval, including repeated occurrences in the following sums. If the cell is safe, its left endpoint is in \(E\). Hence \(I\subset U_{2j+1}\), and \(I+\delta\subset U_{2j}\) for \(0\le\delta\le\epsilon_j\) because \(r+\epsilon_j\le a_j\). On \(U_{2j+1}\setminus U_{2j+2}\) the slope indicator is 1, so \(|I\cap S|\ge0.99r\). Also \(U_{2j}\cap S\subset U_{2j+1}\), and hence \(|(I+\delta)\cap S|\le |(I+\delta)\cap U_{2j+1}|\). 

A finite average chooses a good translate. Let \(L=\lfloor\epsilon_j/r\rfloor\), so \(Lr\ge\epsilon_j/2\) and \(L\ge1\). The intervals \(I+kr\) for \(k=1,\ldots,L\) are disjoint as half-open intervals. For *each* \(I\) the sum of their overlaps with \(U_{2j+1}\) is at most \(|U_{2j+1}|\). Summing over all \(P_{n_j}\) traversals, one of these shifts \(\delta=kr\) has total overlap at most \(P_{n_j}|U_{2j+1}|/L\le0.02P_{n_j}r\). This shift is positive and at most \(\epsilon_j\).

The absolute increment of \(D_j=h(x_\alpha+\delta)-h(x_\alpha)\) on that traversal is \(\bigl|\,|(I+\delta)\cap S|-|I\cap S|\,\bigr|\), by the integral identity for \(h\) (the two terms \(r\) cancel, and reversing orientation changes only the sign). Summing the lower bound for safe traversals and using nonnegativity for the others gives
\[
 \sum_{i<P_{n_j}}|D_j((i+1)/P_{n_j})-D_j(i/P_{n_j})|
 \ge (0.99^2-0.02)P_{n_j}r\ge0.95 P_{n_j}r.
\]
The family of chronological intervals is admissible and every weight is at least \(w_{P_{n_j}}\). By (1), \(V_w(D_j)\ge0.95c_\alpha>0\), whereas \(N_w((x_\alpha+\delta)-x_\alpha)=\delta\le1/(j+1)\to0\). The shifted paths and all their images have finite variation. This proves discontinuity at the continuous path \(x_\alpha\) for every positive exponent, with a single generator.

## Positive continuity

**Theorem 2.** For any Waterman weights, a locally Lipschitz generator induces norm continuity at every finite-variation function \(f\) with \(V_{w^{(m)}}(f)\to0\), where \(w^{(m)}_i=w_{m+i}\).

Let \(w\) be any reciprocal Waterman sequence, \(h\) locally Lipschitz and \(f_n\to f\) in \(N_w\). Suppose \(V_{w^{(m)}}(f)\to0\) for the shifted weights \(w^{(m)}_i=w_{m+i}\). The norm controls uniform differences: the single interval from 0 to \(t\) bounds \(w_0|u(t)-u(0)|\) by \(V_w(u)\), so \(\|u\|_\infty\le|u(0)|+V_w(u)/w_0\). Hence the ranges of \(f_n,f\) share a compact interval and \(h\) has one Lipschitz constant \(L\) there. For a family of intervals first take its initial \(m\) terms (or all terms if fewer); the variation of \(h\circ f_n-h\circ f\) from these is at most \(2L\|f_n-f\|_\infty\sum_{i<m} w_i\). The remaining terms are bounded by
\[
 L\big(V_{w^{(m)}}(f_n)+V_{w^{(m)}}(f)\big)
 \le L\big(V_w(f_n-f)+2V_{w^{(m)}}(f)\big).
\]
The last step uses subadditivity and \(w_{m+i}\le w_i\). The value at zero is at most \(L\|f_n-f\|_\infty\). Consequently, uniformly over interval families, 
\[
 N_w(h\circ f_n-h\circ f)\le L\|f_n-f\|_\infty(1+2W(m))+L V_w(f_n-f)+2L V_{w^{(m)}}(f).
\]
Here \(W(m)=\sum_{i<m}w_i\). First choose \(m\) to make the tail small, then \(n\) to make the remaining terms small. This proves Theorem 2.

For proper weights (\(\lambda_n\to\infty\)), Bugajewski et al. ([Theorem 17 (iii),(iv), following Definitions 7–8](https://d-nb.info/1137598638/34#page=29)) record Prus–Wiśniowski’s theorem ([Prus–Wiśniowski, 2008](https://doi.org/10.1016/j.jmaa.2008.02.014)): all functions of finite variation have vanishing tails if the Shao–Sablin index \(\limsup W(2n)/W(n)<2\). Here \(W(n)=\sum_{i<n}w_i\). Combine it with the acting criterion of [Pierce and Waterman (2004), p. 756](https://doi.org/10.1090/S0002-9939-03-07129-6), recalled by [Bugajewski et al., §1, PDF p. 2](https://d-nb.info/1137598638/34#page=2): an acting autonomous generator is locally Lipschitz. This is an acting criterion, not continuity of the operator. The strict limsup condition is equivalently the existence of \(c<2\) with \(W(2n)\le cW(n)\) eventually. If the original positive \(\lambda_i\) are bounded, the reciprocal weights are bounded above and away from zero, so the Waterman norm is equivalent to the Jordan norm by termwise comparison. The Jordan variation equals the supremum over disjoint interval families with constant weight 1: nondegenerate intervals can be ordered and completed to a partition, adding only nonnegative terms. Consequently the ordinary autonomous \(BV\) theorem ([Appell et al., Theorems 3.1.1 and 3.1.7, pp. 42–43 and 46](https://publications.mfo.de/bitstream/handle/mfo/1403/OWP2019_04.pdf?isAllowed=y&sequence=1#page=48)) applies in this case as well. The latter explicitly credits Maćkowiak’s 2017 proof ([Maćkowiak, 2017](https://doi.org/10.1007/s00010-017-0491-x)) and a shorter proof by Reinwand; it questions the correctness of the much earlier claim by Morse.

Bugajewski et al. ([Remark 5, PDF p. 31](https://d-nb.info/1137598638/34#page=31)) already give \(\lambda_n=\log(n+1)\) as a proper example of index two and establish that continuous functions without vanishing shifted variation exist at index two. This does not assert discontinuity of an acting composition operator. For every positive logarithmic exponent the index is two: \(w_{2i+1}/w_i\to1\), as follows from \(\log(i+2)\le\log(2i+3)\le\log(i+2)+\log2\). The same holds for \(w_{2i}/w_i\). Pairing summands of \(W(2n)\), for every \(c<2\) the pair \(w_{2i}+w_{2i+1}\ge cw_i\) for all sufficiently large \(i\); summing gives \(W(2n)\ge cW(n)-D\) with fixed \(D\). The divergence of \(W\) and its upper bound \(W(2n)\le2W(n)\) give the index. The stronger familiar asymptotic \(W(n)\sim n/(\log n)^\alpha\) follows by discarding \(i<n^\beta\), \(0<\beta<1\): their contribution \(O(n^\beta)\) is negligible compared with \(n/(\log n)^\alpha\), and the rest lies between the endpoint weight and \(\beta^{-\alpha}(\log n)^{-\alpha}\); let \(\beta\uparrow1\). We make no classification for general index-two weights.

## Related work

The earlier [Wiener variation note](https://github.com/alexlegeartis/MathNotSlop/blob/5d7ac72db523ef9ebf0f7ca5497516535b84b7e1/results/analysis-and-dynamical-systems/appell-wiener-variation-composition-discontinuity/note.pdf) supplies the multiscale slope-detection idea; the logarithmic branching and arbitrary-family variation bound here address a different question. [Gulgowski (2019)](https://doi.org/10.1515/forum-2018-0214) studies nonautonomous operators. No historical firstness is claimed.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/997104e57776cfe474e0d30c862cfcdef45a3402/results/analysis-and-dynamical-systems/bugajewski-et-al-waterman-composition-discontinuity/lean) verifies the full negative theorem (common homeomorphism, secant bounds, acting, continuous critical-modulus paths, convergent translates and discontinuity), the pointwise positive theorem and logarithmic index-two result without external parameters (A). For the two positive-regime corollaries (B overall), three established results are explicit parameters, not additional axioms: Pierce and Waterman (2004, p. 756), as recalled by Bugajewski et al. (2017, §1), on acting; Prus–Wiśniowski on vanishing tails (Bugajewski et al., Theorem 17), and Appell et al. (2019, Theorems 3.1.1 and 3.1.7, pp. 42–43 and 46) on Jordan BV continuity. Bounded-weight norm equivalence is verified. The upper critical product estimate and \(W(n)\) asymptotic are paper-only. All 23 modules independently replayed; eight named audits used only standard Lean axioms.

## AI Usage

OpenAI Dot developed the critical path, null set, slope construction, shift averaging and Lean proof.

## AI Reviewers

A separate OpenAI Dot review checked the question, proof, inputs and formal scope and independently replayed the accepted Lean sources.

## Revision history

The revision retains the theorem and common generator, replacing interpolation, infinite products and continuous averaging with a recursive left-sample limit, finite exponential estimates and discrete shift averaging. The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/bugajewski-et-al-waterman-composition-discontinuity/note.pdf) remains available.

## References

1. Dariusz Bugajewski, Klaudiusz Czudek, Jacek Gulgowski and Jędrzej Sadowski. On some nonlinear operators in ΛBV-spaces. Journal of Fixed Point Theory and Applications 19(4):2785–2818, 2017. [doi:10.1007/s11784-017-0450-0](https://doi.org/10.1007/s11784-017-0450-0)

2. Franciszek Prus–Wiśniowski. Separability of the space of continuous functions that are continuous in Λ-variation. Journal of Mathematical Analysis and Applications 344(1):274–291, 2008. [doi:10.1016/j.jmaa.2008.02.014](https://doi.org/10.1016/j.jmaa.2008.02.014)

3. Jürgen Appell, Daria Bugajewska, Piotr Kasprzak, Nelson Merentes, Simon Reinwand and José Luis Sánchez. Applications of BV Type Spaces. Oberwolfach Preprints OWP 2019-04, 2019. [doi:10.14760/OWP-2019-04](https://doi.org/10.14760/OWP-2019-04)

4. Piotr Maćkowiak. On the continuity of superposition operators in the space of functions of bounded variation. Aequationes Mathematicae 91(4):759–777, 2017. [doi:10.1007/s00010-017-0491-x](https://doi.org/10.1007/s00010-017-0491-x)

5. Jacek Gulgowski. Uniform continuity of nonautonomous superposition operators in ΛBV-spaces. Forum Mathematicum 31(3):713–726, 2019. [doi:10.1515/forum-2018-0214](https://doi.org/10.1515/forum-2018-0214)

6. Pamela B. Pierce and Daniel Waterman. On the invariance of classes ΦBV, ΛBV under composition. Proceedings of the American Mathematical Society 132(3):755–760, 2004. [doi:10.1090/S0002-9939-03-07129-6](https://doi.org/10.1090/S0002-9939-03-07129-6)
