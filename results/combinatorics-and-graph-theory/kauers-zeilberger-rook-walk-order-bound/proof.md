# Kauers–Zeilberger high-dimensional rook walks: order at most dimension

Status: independently AI-reviewed proof. No human or Lean certification. One historical question, first publicly posed 2010. Source M. Kauers and D. Zeilberger, The computational challenge of enumerating high-dimensional rook walks, Advances in Applied Mathematics 47 (2011), 813–819, DOI 10.1016/j.aam.2011.03.004; preprint arXiv:1011.4671, 21 November 2010. Primary §2 https://www3.risc.jku.at/publications/download/risc_4182/rooks.pdf#page=2; journal https://www.algebra.uni-linz.ac.at/people/mkauers/publications/kauers11b.pdf#page=3. Exact excerpt (22 words): “The recurrences for \(d\)-dimensional rook walks turn out (empirically) to have order \(d\) (for \(2\le d\le12\)).” The authors then explicitly ask for a proof of this upper bound or a realistic weaker bound, and realistic bounds on degrees of polynomial coefficients. Their §4 exact term generation previously took \(O(n^2d^3)\) operations before higher-dimensional guessing; they list guessed recurrences through dimension 12. Earlier 2010 Erickson–Fernando–Tran ask for recurrence or its order/degree in dimensions >3, Open Question 2 https://zimmer.fresnostate.edu/~khangt/Rook-Queen.pdf#page=9; same research question, not separately counted. Source author supplement https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/rooks.html.

## Theorem
For all integers \(d\ge1\), let \(a_d(n)\) count positive axis-step rook walks from the origin to \((n,\ldots,n)\), allowing any positive integral displacement along one axis in each step. There is an explicit \(d\)-dimensional polynomial transfer system, with coefficients divided by \((n+1)^d\), degree at most \(d\). In particular a nontrivial scalar polynomial-coefficient homogeneous recurrence of order \(r\le d\) and degrees at most \(dr(r+1)/2\le d^2(d+1)/2\) holds identically for \(n\ge1\). The system computes terms at every \(n\ge1\) even if some scalar leading coefficient vanishes. The value at zero is 1. If desired multiply scalar coefficients by \(n\) to make it an identity at \(n=0\) too. No claim of minimal order exactly \(d\) or minimal degrees.

## Proof
The multivariate GF is \(F(x)=1/(1-\sum_i x_i/(1-x_i))\), since a walk is a sequence of positive axis-steps. Define \(y_n(t)=[z^n]\exp(tz/(1-z))\). For \(n\ge1\),
\[
y_n(t)=\sum_{r=1}^n\binom{n-1}{r-1}t^r/r!,\qquad y_0=1.
\]
These are generalized Laguerre polynomials \(L_n^{(-1)}(-t)\). Coefficientwise integration of the exponential against \(e^{-t}\) gives \(F(x)\) since \(\int_0^\infty e^{-t}t^jdt=j!\). Every formal coefficient involves only finitely many powers of \(t\), hence valid. Thus
\[
a_d(n)=\int_0^\infty e^{-t}y_n(t)^d\,dt.
\]
The following identities follow directly from the displayed coefficient formula or the generating function:
\[
t y_n''+t y_n'-n y_n=0,\quad
(n+1)y_{n+1}=(n+t)y_n+t y_n',\quad y_{n+1}'=y_n+y_n'.
\]
For the ODE, the coefficient relation is \((r+1)r a_{r+1}+(r-n)a_r=0\). For the third identity, differentiating the GF in \(t\) gives multiplication by \(z/(1-z)\). For the second, the coefficient of \(t^r\) on the RHS is \((n+r)\binom{n-1}{r-1}/r!+\binom{n-1}{r-2}/(r-1)!\), which equals \((n+1)\binom n{r-1}/r!\) by the binomial ratio and boundary conventions for \(n\ge1\); also holds for \(n=0\).

For \(0\le k\le d,\ l\ge0\), set \(I_{k,l}(n)=\int_0^\infty e^{-t}t^l y_n^{d-k}(y_n')^k\,dt\). For \(l\ge1\), integrate the derivative of the integrand, whose primitive vanishes at both boundaries. Using the ODE, the result is
\[
(k+1) I_{k,l}-(d-k)I_{k+1,l}
=lI_{k,l-1}+knI_{k-1,l-1}.
\]
Omit terms with zero prefactors, including out-of-range indices. For \(l=0,k=0,n\ge1\), the same boundary argument holds because \(y_n(0)=0\), so \(I_{0,0}=dI_{1,0}\).

Choose \(v_n=(I_{0,0},I_{2,0},\dots,I_{d,0})^\top\), dimension \(d\), with just the first entry when \(d=1\). Write \(I_{k,l}=J_{k,l}(n)v_n\), where \(J_{k,0}\) is the corresponding coordinate row, and \(J_{1,0}=J_{0,0}/d\). Proceed by increasing \(l\), then decreasing \(k=d,\ldots,0\):
\[
J_{k,l}=\frac{lJ_{k,l-1}+knJ_{k-1,l-1}+(d-k)J_{k+1,l}}{k+1}.
\]
These rational polynomial rows have degree at most \(l\) by this triangular induction.

At the next integer, the shift identities give
\[
(n+1)^d I_{k,0}(n+1)
=(n+1)^k\int_0^\infty e^{-t}[ny_n+t(y_n+y'_n)]^{d-k}(y_n+y'_n)^k\,dt.
\]
For each retained \(k\), its exact polynomial row is
\[
P_k(n)=\sum_{a=0}^{d-k}\sum_{b=0}^{a+k}
\binom{d-k}{a}\binom{a+k}{b}n^{d-k-a}(n+1)^k J_{b,a}(n).
\]
Every summand has degree at most \(d\), and therefore these rows form a \(d\times d\) matrix \(P(n)\) with degree at most \(d\) and
\[
v_{n+1}=P(n)v_n/(n+1)^d,\qquad v_1=(d!, (d-2)!,\dots,0!)^\top.
\]
The initial condition follows from \(y_1=t\) and \(y'_1=1\). This establishes the transfer system constructively.

For scalar elimination take \(Q_0=I_d\), \(Q_j(n)=P(n+j-1)\cdots P(n)\), \(p_j=e_0^\top Q_j\) (first coordinate row), and \(D_j=\prod_{h=1}^j(n+h)^d\), with \(D_0=1\). Hence \(D_ja_d(n+j)=p_j(n)v_n\), with \(\deg p_j\le jd\). Let \(r\) be the first index at which the rows \(p_0,\dots,p_r\) are dependent over \(\mathbb Q(n)\); \(1\le r\le d\). Choose \(r\) columns making the first \(r\) rows independent. The signed \(r\times r\) minors \(\lambda_j\) obtained by deleting row \(j\) in these selected columns give a nonzero left dependence with \(\lambda_r\ne0\). It holds in all columns, since these columns span the column space over \(\mathbb Q(n)\). Thus \(\sum_j \lambda_j(n)D_j(n)a_d(n+j)=0\) as a polynomial-coefficient identity for all \(n\ge1\). The determinant degree is at most \(d(r(r+1)/2-j)\), and \(\deg D_j=jd\), so each coefficient has degree at most \(dr(r+1)/2\). Clear constant rational denominators. No need to divide by a leading coefficient. This proves the requested realistic order and an explicit cubic degree bound.

## Consequence and diagnostic
The transfer matrix includes only finitely many \(J_{k,l}\) with \(l\le d\). After one polynomial precomputation, Horner evaluation and multiplication give all first \(N\) terms in \(O(d^3N)\) rational arithmetic operations, excluding bit complexity/precomputation. Polynomial precomputation and scalar determinants do not depend on \(N\). The recurrence can be extracted without guessing; a proposed recurrence can also be certified by verifying its exact row identity with the above \(p_j/D_j\) when it satisfies that identity. Failure of this sufficient test alone is not a disproof.

Exact polynomial-arithmetic tests for \(d=1,\ldots,5,n=1,\ldots,4\) agree with independent direct finite polynomial moment expansion. Rows: d1 1,2,4,8; d2 2,14,106,838; d3 6,222,9918,486924; d4 24,6384,2306904,964948464; d5 120,291720,1085674320,4927561419120. Scalar elimination for d1 yields \(2a(n)-a(n+1)=0\), for d2 \(9na(n)-2(5n+7)a(n+1)+(n+2)a(n+2)=0\), matching source. For d3 after primitive rescaling the coefficients are
\[
192n^2(n+1)(35n+88),\ 
-(n+1)(11305n^3+59889n^2+100586n+54864),\
(n+2)(4655n^3+30114n^2+63493n+43362),\
-2(n+2)(n+3)^2(35n+53).
\]
For d4 primitive max degree 9. These small symbolic recurrences were replayed on generated terms up to n10; diagnostics are not proof. No claims regarding all specific guessed d2–12 recurrences or minimality. No bit complexity or measured wall-clock assertion.

## Related Work and Scope
Source acknowledges 2D recurrence and general diagonal holonomicity; Koutschan previously certified 3D, and Jin–Nebel 2012 gave a directly combinatorial proof in dimension 2 (https://www.combinatorics.org/ojs/index.php/eljc/article/view/v19i1p57). Apagodu–Zeilberger general creative-telescoping bounds are credited in primary; present special reduction uses the Laguerre differential equation and a boundary identity to eliminate one of d+1 degree-zero moments. Indexed exact searches for high-dimensional rook walks/order/Laguerre, Koutschan, general diagonal recurrence, and modern materials found no all-d sharp upper bound or this system. This is not a claim of exhaustive firstness. MathNotSlop main ff3b1056852be92975503c1272774b203752d7c7 checked, no exact match. Direct full Left to Solve 92,201 rows no match (only related OEIS A096121 full-spectrum 2×n walks); TrueTuring research and conjecture catalogues, aiXiv, EulerSolve, ProbXiv and Hexagon directly fetched, no matching subject; ProbXiv and Hexagon search for rook walks returned no relevant record. Zenodo DataCite timed out; indexed searches did not locate matching deposit, archive uncertainty retained. Classical Laguerre integral/holonomic theory explicitly credited; no novelty claim for these general tools. The result addresses §2 order upper bound and concrete degree bound jointly, not all asymptotic conjectures or fixed-n variable-d questions in the paper. No prize eligibility stated.

AI Usage: OpenAI Dot independent subagent developed the transfer proof, checked primary and archive results, and ran exact small symbolic diagnostics. Separate independent OpenAI Dot mathematical and source review passed.


Independent root review PASS (2026-12-26) on source §2, Laguerre shifts, moment reduction, degree and signed minors. Additional closest prior: Bostan–Chyzak–van Hoeij–Pech arXiv:1105.4456 proves minimal order 3 and exact hypergeometric GF only in dimension three; now credited. No claim of all-d minimality.
