# Milovanović (2016/2017) Conjectures 1 and 2: cardinal B-spline recurrence coefficients

Status: both original conjectures proved in full, including analytic all-orders expansion; independent root source and mathematical review PASS. Two original questions in one note. ★3. No irreducibility/coprimality claim.

## Primary
Gradimir V. Milovanović, Symbolic–numeric computation of orthogonal polynomials and Gaussian quadratures with respect to the cardinal B-spline, Numerical Algorithms 76 (2017), 333–347. Received 24 August 2016, accepted 13 December 2016, published online 26 December 2016. DOI 10.1007/s11075-016-0256-y.
Author full paper in scientific-activity compilation https://www.mi.sanu.ac.rs/~gvm/GVM_Naucne_aktivnosti_2017.pdf#page=121 and Conjecture 2 at printed p.347, PDF p.135 (verified by direct pdftotext).
For monic orthogonal polynomials on [0,m] with respect to the (unit-normalized) cardinal B-spline of order m, the diagonal recurrence coefficient is m/2. For each k≥1, the conjecture asserts as m→∞:
\[
\beta_k^{[m]}=
\frac{k m}{12}-\frac{k(k-1)}{20}
+\frac{4k(k-1)(k-2)}{525m}
+\frac{2k(k-1)(k-2)(5k-9)}{2625m^2}
+\frac{2k(k-1)(k-2)(552k^2-1279k+255)}{1010625m^3}
+O_k(m^{-4}).
\]
We prove this, with convergent full Laurent expansion in 1/m for each fixed k.

## Proof
The cardinal B-spline density is that of S_m=sum of m independent uniform[0,1] variables (by the usual recursive convolution; source uses this order convention). Put Y_m=sqrt(12/m)(S_m−m/2) and e=1/m. Denote by b_k(e) the monic recurrence off-diagonal coefficient of Y_m, so b_k(e)=(12/m) beta_k^[m]. Its centered symmetric law has mean zero and variance one.

For fixed-degree moments, work with formal moment generating series. The identity
\[
E e^{tY_m}=\left(\frac{\sinh(\sqrt{3/m}\,t)}{\sqrt{3/m}\,t}\right)^m
=\exp\left(t^2/2+\sum_{j\ge1}c_j e^j t^{2j+2}\right)
\]
has rational constants c_j=12^{j+1}B_{2j+2}/((2j+2)(2j+2)!), from the Taylor expansion of log(sinh x/x), with Bernoulli numbers B_2=1/6 and B_4=−1/30. The first four c_j are −1/20, 1/105, −3/1400, 1/1925. Each fixed moment is a polynomial in e because for a given t-degree only finitely many monomials from the exponential can contribute. Even though Y_m was defined only for integers m, these moment polynomials extend formally to arbitrary e near zero, with standard Gaussian values at e=0.

Let He_i be the probabilists' monic Hermite polynomials, with generating function exp(tx−t²/2). Define N×N matrix
G_N(e)_{ij}=E[He_i(Y_m)He_j(Y_m)]/i!, 0≤i,j<N.
It equals the identity at e=0. Multiplying the two generating functions gives
\[
\sum_{i,j\ge0}\frac{E[He_i(Y_m)He_j(Y_m)]}{i!j!}s^i u^j
=e^{su}\sum_{r\ge0}F_r(s+u)e^r,
\quad
\sum_{r\ge0}F_r(v)e^r=\exp\left(\sum_{q\ge1}c_q e^q v^{2q+2}\right).
\]
Thus F_0=1 and degree F_r≤4r. If f_{r,l}=[v^l]F_r(v), write G_N=I+sum_{r≥1}e^r A_r. For each l, let a=(l+i−j)/2 and b=l−a. A term with a,b nonnegative integers contributes
\[
(A_r)_{ij}=\sum_l f_{r,l}\binom{l}{a}j^{\underline b}.
\]
Interpret invalid a,b as zero. Here j^{\underline b}=j(j−1)...(j−b+1); it automatically vanishes when j is a nonnegative integer less than b. This follows by extracting s^i u^j using the exponent e^{su}. The determinant G_N has positive value 1 at e=0. Let L_N(e)=log det G_N(e)=sum_{r≥1}ell_r(N)e^r, defined analytically near zero. As G_N is the Gaussian-Hermite moment matrix normalized by rows, triangular monic change of basis to the orthogonal polynomials for e=1/m gives det G_N=product_{i=0}^{N−1}H_i/i!, where H_i are squared norms. Hence
\[
b_k(e)=k\,\exp\{L_{k+1}(e)+L_{k-1}(e)-2L_k(e)\}.
\]
This equality also shows for fixed k an analytic extension around e=0, since the finite determinants are polynomials with nonzero constant term. Set G_0 the empty matrix, det=1.

### All-orders polynomial theorem
For each r≥1, ell_r(N) is polynomial in N of degree ≤2r+1 for every integer N≥0. Indeed expand
\[
\ell_r(N)=[e^r]\sum_{q=1}^r\frac{(-1)^{q+1}}q\operatorname{tr}\left(\sum_{h=1}^r e^h A_h\right)^q.
\]
Every trace term specifies an ordered composition r_1+...+r_q=r and a monomial degree l_\nu≤4r_\nu from F_{r_\nu}, and sums over closed index walks i_0,...,i_q=i_0 with edge offsets i_\nu−i_{\nu−1}=b_\nu−a_\nu. The fixed a_\nu,b_\nu satisfy a_\nu+b_\nu=l_\nu. Since the walk closes, sum a_\nu=sum b_\nu=(sum l_\nu)/2≤2r. For fixed offsets, write i_\nu=x+d_\nu, d_0=d_q=0. The contribution is a constant times a polynomial in x of degree sum b_\nu≤2r, with product factors (x+d_\nu)^{underline b_\nu}. The permitted starting x are the integers from −min d_\nu to N−1−max d_\nu. This interval has length N−(max d−min d). A Faulhaber sum of a polynomial over affine integer endpoints is polynomial in N of degree ≤2r+1. It is the true finite sum when the interval is nonempty or length zero. If N<span(d), the polynomial convention for the empty interval is minus the sum of the same polynomial over x from N−max d to −min d−1. For each of these x, the index walk visits a negative index and a nonnegative index (its minimum is ≤−1 and maximum is ≥N≥0). A closed walk contains an edge i<0≤j. On that edge, b−a=j−i yields b>j, so the factor j^{underline b}=0. Thus the reversed sum is zero, exactly matching the actual empty sum. The polynomial formula holds for all N≥0. Summing finitely many trace terms proves the theorem.

The second discrete difference ell_r(k+1)+ell_r(k−1)−2ell_r(k) has degree ≤2r−1. Expanding its exponential, the coefficient of e^r has degree ≤2r−1 (each product with total order r and q≥1 has degree ≤2r−q). Multiplication by k gives degree ≤2r for [e^r]b_k(e). This gives a universal all-orders method: every coefficient is polynomial in k, determined by finitely many exact rational evaluations. We do not claim a sharper degree bound.

### The first four coefficients
The log determinant trace expressions at orders 1,2,3,4 are respectively
tr A1,
tr A2−tr A1²/2,
tr A3−tr A1A2+tr A1³/3,
tr A4−tr A1A3−tr A2²/2+tr A1²A2−tr A1⁴/4.
Here
F1=−v⁴/20,
F2=v⁶/105+v⁸/800,
F3=−3v⁸/1400−v¹⁰/2100−v¹²/48000,
F4=v¹⁰/1925+269v¹²/1764000+v¹⁴/84000+v¹⁶/3840000.
Substitution yields:
ell_1(N)=−N(N−1)(N−2)/10,
ell_2(N)=−N(N−1)(N−2)(31N+33)/4200,
ell_3(N)=N(N−1)(N−2)(5N²−50N+63)/3500,
ell_4(N)=N(N−1)(N−2)(19874N³−133350N²+191699N+1137)/16170000.
These are exact polynomial identities. To make the finite arithmetic completely reproducible, the following Python 3 standard-library certificate independently evaluates the indicated trace expressions at N=0,...,2r+1 for each r. This is a sufficient set by the polynomial-degree theorem (not numerical extrapolation). The same calculation was executed using exact Fraction matrices for N=0,...,18, with exact zero residuals and no floating point. The minimal certificate can be executed in seconds.

    from fractions import Fraction as Q
    from math import comb, factorial
    from itertools import product
    F = [{}, {4:Q(-1,20)}, {6:Q(1,105),8:Q(1,800)},
         {8:Q(-3,1400),10:Q(-1,2100),12:Q(-1,48000)},
         {10:Q(1,1925),12:Q(269,1764000),14:Q(1,84000),16:Q(1,3840000)}]
    def mat(n,r):
        A=[[Q(0) for j in range(n)] for i in range(n)]
        for i,j in product(range(n),repeat=2):
            for l,c in F[r].items():
                if (l+i-j)%2: continue
                a=(l+i-j)//2; b=l-a
                if min(a,b,i-a,j-b)<0: continue
                A[i][j]+=c*comb(l,a)*Q(factorial(j),factorial(j-b))
        return A
    def mul(A,B):
        n=len(A)
        return [[sum((A[i][s]*B[s][j] for s in range(n)),Q(0))
                 for j in range(n)] for i in range(n)]
    def tr(A): return sum((A[i][i] for i in range(len(A))),Q(0))
    def trp(A,B):
        return sum((A[i][j]*B[j][i] for i,j in product(range(len(A)),repeat=2)),Q(0))
    def actual(n):
        a,b,c,d=[mat(n,r) for r in range(1,5)]
        aa=mul(a,a)
        return [tr(a),tr(b)-trp(a,a)/2,tr(c)-trp(a,b)+trp(aa,a)/3,
                tr(d)-trp(a,c)-trp(b,b)/2+trp(aa,b)-trp(aa,aa)/4]
    def expected(n):
        v=n*(n-1)*(n-2)
        return [Q(-v,10), Q(-v*(31*n+33),4200),
                Q(v*(5*n*n-50*n+63),3500),
                Q(v*(19874*n**3-133350*n*n+191699*n+1137),16170000)]
    for n in range(10):
        a,b=actual(n),expected(n)
        assert all(a[r]==b[r] for r in range(4) if n<=2*(r+1)+1)

Taking the second differences at k and exponentiating gives
\[
b_k(e)=k-\frac35 k(k-1)e
+\frac{16}{175} k(k-1)(k-2)e^2
+\frac8{875}k(k-1)(k-2)(5k-9)e^3
+\frac8{336875}k(k-1)(k-2)(552k^2-1279k+255)e^4
+O_k(e^5).
\]
For explicit elementary checking, if D_j are the second differences of ell_j, the exponential coefficients are D_1, D_2+D_1²/2, D_3+D_1D_2+D_1³/6, D_4+D_1D_3+D_2²/2+D_1²D_2/2+D_1⁴/24. Substitute the four displayed polynomials. Since beta_k^[m]=(m/12)b_k(1/m), this proves all five terms of the original conjecture for every fixed k≥1. The error O_k(m^-4) follows from analyticity near e=0, and the same method gives all further terms.

## Related work and exact priority
The original article itself computes the first 60 symbolic coefficients, uses the usual moment method and gives the conjectured asymptotic. Walter Gautschi, Polynomials orthogonal with respect to cardinal B-spline weight functions, Numerical Algorithms 76 (2017), 1099–1107, DOI10.1007/s11075-017-0298-9, provides a numerical discretization approach and symbolic variable-precision Matlab calculations; its abstract and accessible primary sections are about the computation, not the general all-k coefficient identity. Author full text in selected works https://www.cs.purdue.edu/homes/wxg/SelectedWorks/WGvol4.pdf#page=154. Citations of the original include other quadrature methods and 2020 symbolic Bernstein coefficient work, not the exact conjecture. Targeted searches for title, DOI, exact formula, B-spline recurrence asymptotics and conjecture found no exact later closure. No absolute firstness claim.
Main catalogue blob 9948f763a503b6b53e6652118827251c861a76c0 (708336 characters), exact author/title/DOI/B-spline recurrence search zero. Complete official Left to Solve export https://lefttosolve.com/api/solved 88832 rows, zero exact candidates. 
Canonical key: milovanovic-2016-2017-conjecture2-cardinal-bspline-recurrence-all-index-asymptotics
Attempt ID: topology-20261225-milovanovic-bspline-hermite-trace-polynomials-01
AI usage: OpenAI Dot mathematical research agent derived proof, checked source, screened literature and performed exact rational verification. Separate OpenAI Dot parent independently verified both formulas, parity determinant factorization, row-normalized Gram identity, small-boundary trace-walk proof, and exact rational trace certificate and symbolic second differences. No human/Lean review claimed.

## Amendment 19:07 UTC: Conjecture 1 now also solved in full
The same primary paper, printed p.345 (PDF p.133, directly read using pdftotext), Conjecture 1 separately asserts that for every k≥3,
\[
\beta_k^{[m]}=C_k\frac{q_{s_{k-3}}(m)\,q_{s_k}(m)}
{q_{s_{k-2}}(m)\,q_{s_{k-1}}(m)},
\qquad s_j=\frac{2j^2-1+(-1)^j}{8}=\lfloor j^2/4\rfloor,
\]
where the q's are algebraic polynomials with integer coefficients of the prescribed degrees s_j and C_k are rational constants. This is a second exact original question, now affirmed. Both questions are grouped in one publication note, with two exact original keys.

### Proof of Conjecture 1
Put X_m=S_m−m/2, and let mu_{2j}(m)=E X_m^{2j}. Odd moments vanish. The generating function is
\[
E e^{tX_m}=(\sinh(t/2)/(t/2))^m
=\exp(m\{t^2/24+O(t^4)\}).
\]
In each fixed positive even degree 2j, the moment is a rational polynomial in m, divisible by m, of degree exactly j with leading coefficient equal to the corresponding centered Gaussian moment of variance 1/12. This follows by extracting [t^{2j}] from the exponential; its m^j term comes uniquely from the j-th power of t²/24. Also mu_0=1.

Define parity Hankel determinants
\[
E_r(m)=\det(\mu_{2(i+j)}(m))_{0\le i,j<r},
\qquad O_r(m)=\det(\mu_{2(i+j+1)}(m))_{0\le i,j<r},
\]
with empty determinants equal to one. Each term in the determinant E_r has degree ≤sum_i i+sum_j j=r(r−1). Its top coefficient is precisely the determinant of the even-index Gaussian moment matrix, by the moment leading coefficients. This is strictly positive because it is a Gram matrix of linearly independent even monomials under the nondegenerate Gaussian law. Thus deg E_r=r(r−1). Similarly deg O_r=r² with positive top coefficient, because the corresponding odd-monomial Gaussian moment matrix is positive definite. The row factors show m^{r−1}|E_r for r≥1 (rows i≥1), and m^r|O_r for all r. This proves E_{r+1}/m^r and O_{r+1}/m^{r+1} are rational polynomials of exact degrees r² and r(r+1), respectively.

Now set q_{s_{2r}} to be the primitive integer normalization with positive leading coefficient of E_{r+1}/m^r and q_{s_{2r+1}} the same normalization of O_{r+1}/m^{r+1} (r≥0). These degree formulas agree exactly with s_j=floor(j²/4), which is strictly increasing for j≥1. Both j=0 and j=1 give degree zero and primitive normalization 1. The source's first two nonconstant examples follow directly; e.g., E_2/m=(5m−3)/360, hence q_{s_2}=5m−3. Its others are consistent with primitive normalization, but individual matching is unnecessary.

Let Delta_n be the n×n full Hankel determinant of the centered law X_m. Simultaneously reorder its rows and columns by parity. Since all odd moments vanish, the matrix becomes a block diagonal matrix, hence
\[
\Delta_{2r}=E_rO_r,\qquad \Delta_{2r+1}=E_{r+1}O_r.
\]
Every determinant is positive when m is a positive integer because X_m has a density positive on its support interior, so polynomials of finite degree have positive nonzero norms. The monic recurrence coefficient has determinant formula
\(\beta_k^{[m]}=\Delta_{k+1}\Delta_{k-1}/\Delta_k^2\)
(the center shift does not affect it). For k=2r≥4, this is E_{r+1}O_{r−1}/(E_r O_r). Powers of m cancel exactly because r+(r−1)=(r−1)+r, and substituting the primitive polynomials gives the asserted fraction times a nonzero rational constant. For k=2r+1≥3, it is E_r O_{r+1}/(E_{r+1}O_r). The powers cancel because (r−1)+(r+1)=r+r; again the polynomial indices match the statement. In both cases the rational constant is positive by the positive-leading normalization and positivity of the leading asymptotic. Explicitly if a_j denotes the leading coefficient of q_{s_j}, then C_k=(k/12) a_{k−2} a_{k−1}/(a_{k−3} a_k), either by the proven Conjecture 2 leading term or directly by Gaussian Gram determinants. No assumptions about irreducibility or coprimality are made, as the original conjecture does not ask them. This proves Conjecture 1 in full.

Canonical second question key: milovanovic-2016-2017-conjecture1-cardinal-bspline-recurrence-rational-factorization
Shared attempt ID: topology-20261225-milovanovic-bspline-hermite-trace-polynomials-01 (C1 addressed as adjacent distinct question in same proof pipeline).
Exact source p.345, same bibliographic record and priority searches, full official LTS 88832 zero and main9948f763 zero. Ordinary Hankel determinant formula and parity factorization are classical ingredients; the specific all-index polynomial degree/normalization establishes original C1.

