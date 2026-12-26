# Gaussian Hurwitz stability: strict monotonicity and full leading asymptotic equivalent

26 December 2026. Full leading multiplicative equivalent with explicit convergent expectation for the constant, and strict monotonicity. Independent root-agent mathematical review PASS. No experiments, numerical evaluation of the constant, or all-orders expansion claim. This is one numbered source problem with two separately formulated clauses.

## 1. Original source and scope

Armengol Gasull, "Some open problems in low dimensional dynamical systems", arXiv:2012.02524v1, December 2020, https://arxiv.org/pdf/2012.02524v1#page=22, §5.3 (Eq. (18), Problem 21), SeMA Journal 78 (2021), DOI 10.1007/s40324-021-00244-3. In the PDF rendered as 37 pages, Problem 21 is on the physical page 22. For independent identically distributed N(0,1) coefficients A_0,...,A_n let P_n(z)=Σ_{j=0}^n A_j z^j; p_n is the probability that all its roots have strictly negative real part, equivalently that the zero solution of the associated scalar homogeneous linear differential equation is globally asymptotically stable. The two questions are the asymptotic expansion at infinity and strict decrease of (p_n). Nonzero leading coefficient a.s.; imaginary-axis roots have probability zero, but use strict throughout. The original source reports p_1=1/2, p_2=1/4, p_3=1/16, p_4<1/32 and simulations p_4≈.0092, p_5≈.0007; nothing rests on those simulations. Source prior Anna Cima, Armengol Gasull, Víctor Mañosa, "Stability index of linear random dynamical systems", arXiv:1904.05725v1 (2019), EJQTDE (2021), https://www.math.u-szeged.hu/ejqtde/p8280.pdf, pp. 16–17 (exact n=3 and n=4 comparison) is explicitly credited. The nearby discussion of discrete-time stability probabilities q_n in Eq. (19) is not part of this theorem and not claimed.

We establish both:
(a) p_n≤p_{n−1}/2, with equality at n=1,2 (p_0=1 convention), strict for all n≥3.
(b) There is an explicit finite positive constant C such that
    p_n ∼ C · 2^{−n(n+1)/2} (π n)^{n/4}.                (1)
In particular,
    log p_n = −(log 2)n²/2 + n log n/4
               + ((log π)/4 − (log 2)/2)n + log C + o(1). (2)
This is a full leading multiplicative equivalent and four-term logarithmic asymptotic through the constant. The source does not specify the number of terms in the requested asymptotic expansion; we prove a full leading multiplicative equivalent, not an all-orders power series. Both proofs use classical stability reductions, not a new Routh or Schur transformation.

## 2. Strict monotonicity by a triangular Routh step

Classical fact: a real Hurwitz polynomial with positive leading coefficient has all positive coefficients, since real negative roots contribute positive linear factors, and conjugate roots in left half-plane contribute quadratic factors with positive coefficients.

Let p_n^+ be the Gaussian probability of Hurwitz stability and positive leading coefficient; p_n=2p_n^+ by sign symmetry. Write coefficients a_j in increasing powers. On this positive stable cone a_n,a_{n−1}>0. Split the polynomial into parity parts E(z)=a_n z^n+a_{n−2}z^{n−2}+..., O(z)=a_{n−1}z^{n−1}+a_{n−3}z^{n−3}+..., and set c=a_n/a_{n−1}. The classical first Routh reduction sends it to the degree n−1 polynomial
   R(z)=O(z)+E(z)−c z O(z).
Its leading coefficient is a_{n−1}. The Routh table starts for P with rows E,O and then E−c zO (coefficient row at degree n−2); the table for R starts with the latter two rows. All subsequent rows are precisely the same. Hence for positive a_n,a_{n−1}, P is Hurwitz stable if and only if R is Hurwitz stable, by the classical Routh strict first-column test. The stable case has no zero leading table entry; conversely stable R and positive a_n imply all first-column entries for P positive. Thus no special degenerate-row case intervenes.

For fixed a_n>0 and remaining opposite-parity coefficients, the lower same-parity coefficients are shifted by
   r_i=a_i−c a_{i−1}
for each nonconstant index i<n of the leading parity (if i=0 the coefficient is unchanged). This change, keeping a_n,a_{n−1} and opposite parity fixed, is a translation with Jacobian 1. On the stable R cone all r_i and opposite parity are positive. Conversely their inverse shifts a_i=r_i+c a_{i−1} are positive. The N(0,1) density φ is strictly decreasing on (0,∞), so for shifted coefficients φ(r_i+c a_{i−1})<φ(r_i) and equal for unchanged coefficients. Therefore integrating the exact positive stable cone and replacing shifted densities by their unshifted counterparts yields
   p_n^+ ≤ (∫₀∞ φ(a_n)da_n) p_{n−1}^+ = (1/2)p_{n−1}^+.
The inequality is strict for n≥3 because there is at least one shifted nonconstant coefficient and the positive stable R cone has positive Lebesgue measure (e.g. an open neighborhood of (z+1)^{n−1}, by continuity of roots). For n=2 no shift, and for n=1 direct sign criterion gives p_1=1/2. This also applies to independent identically distributed symmetric absolutely continuous coefficient laws with nonincreasing density on positive half line; strict if the density is strictly decreasing and positive there. Only Gaussian is used below.

## 3. Exact Gaussian integral by Cayley transform

Use the involution u=(z+1)/(z−1) mapping Re z<0 to |u|<1. Set
    Q(u)=(u−1)^n P((u+1)/(u−1)).
For stable P, Q has degree n and leading coefficient c=P(1) nonzero. Its monic normalization q=Q/c is real and all roots in open unit disk. Conversely q any such real monic polynomial and c∈R\{0} gives a Hurwitz polynomial
    P(z)=c P_0(z),  P_0(z)=2^{−n}(z−1)^n q((z+1)/(z−1)).
It is of degree n since q(1)>0 for monic real disk-stable q (each real root w<1 contributes positive factor to q(1), each conjugate pair positive product). P_0(1)=1 by the leading monomial of q. All its coefficients are positive by Hurwitz property and leading sign; equivalently the explicit factors below. Thus the original real stable Gaussian cone, both signs, is exactly this change of variables, up to measure-zero degenerate polynomials.

The coefficient linear map P↦Q is the nth symmetric power of the homogeneous substitution (X,Y)↦(X+Y,X−Y), a real symmetric 2×2 matrix with eigenvalues ±√2. In an eigenbasis on homogeneous degree n forms its n+1 eigenvalues are products λ_1^i λ_2^{n−i}, each of absolute value 2^{n/2}. Consequently its absolute determinant in any basis, including standard monomials, is exactly 2^{n(n+1)/2}. The change Q=c q from c and n nonleading monic coefficients has absolute Jacobian |c|^n. Let D_n⊂R^n be the monic disk-stable coefficient region and V_n its Lebesgue volume. It is open bounded (all coeff bounded by binomial coefficients), nonempty, and has finite positive volume. Write ||P_0||_2 for Euclidean norm of its n+1 coefficient vector. Integrating over c∈R,
  ∫_R |c|^n exp(−c² ||P_0||_2²/2)dc
       = 2^{(n+1)/2} Γ((n+1)/2) ||P_0||_2^{−(n+1)}.
Hence Gaussian density normalization (2π)^{−(n+1)/2} gives the exact identity
  p_n = 2^{−n(n+1)/2} C_n V_n E_{D_n}[||P_0||_2^{−(n+1)}],  (3)
  C_n = Γ((n+1)/2) / π^{(n+1)/2}.
No omitted sign factor: c integration is over entire real line. E_{D_n} means uniform Lebesgue on monic real Schur-stable coefficients. This is not a Gaussian Schur probability. No LDP used in proof.

## 4. Schur recursion, prior coefficient volume, independent reflection coordinates

For real monic q_j of degree j define reversal q_j^*(z)=z^j q_j(1/z). On the unit circle |q_j^*|=|q_j|. Let k_j=q_j(0). For stable q_j, |k_j|<1, and
  q_{j−1} = [q_j−k_j q_j^*]/[z(1−k_j²)].
Rouché on |z|=1 shows q_j−k_j q_j^* has j roots inside disk, including root 0. Division by z gives monic stable q_{j−1}. Conversely from monic stable q_{j−1} and k_j∈(−1,1),
  q_j=z q_{j−1}+k_j q_{j−1}^*,    q_j^*=q_{j−1}^*+k_j z q_{j−1} (4)
gives stable q_j (Rouché again, leading term z q_{j−1}), and inverse formula above by direct subtraction. Base q_0=q_0^*=1. Unique bijection with (−1,1)^j. This is the classical real reflection-coefficient parametrization; credit Schur and Fam–Meditch, "A canonical parameter space for linear systems design", IEEE Trans. Automatic Control 23 (1978), 454–458. The volume result is classical, Adly T. Fam, "The volume of the coefficient space stability domain of monic polynomials", IEEE ISCAS (1989), 1780–1783, https://doi.org/10.1109/ISCAS.1989.100711. The following derivation is self-contained and not claimed new.

At fixed k_j, transformation of j−1 lower coefficient vector a of q_{j−1} to the j−1 nonleading/nonconstant coefficients of q_j equals (I+k_j R)a, where R is reversal on R^{j−1}. Its ±1 eigenspaces have dimensions a_j=ceil((j−1)/2), b_j=floor((j−1)/2). The last new coefficient equals k_j, so full Jacobian is
  (1+k_j)^{a_j}(1−k_j)^{b_j}>0.
Recursion shows uniform D_n is the law of (4) with independent reflection parameters k_j, j=1,...,n, each density on (−1,1) proportional to this expression. Its normalizer is
  I_j = ∫_{−1}^1 (1+k)^{a_j}(1−k)^{b_j} dk
      = 2^j a_j! b_j!/j!,
so V_n=∏_{j=1}^n I_j. With r≥0, I_{2r+1}=I_{2r+2}=√π Γ(r+1)/Γ(r+3/2): the latter integrand is (1+k)(1−k²)^r, whose odd term integrates to 0. This agrees Fam's exact volume formulas, including V_1=2,V_2=4,V_3=16/3.

Define D̃_n=C_n V_n, avoiding conflict with region D_n. D̃_0=1. The preceding formulas give ratios
  D̃_{2m}/D̃_{2m−1}=1 (m≥1),
  D̃_{2m+1}/D̃_{2m} = R_m:= Γ(m+1)²/[Γ(m+1/2)Γ(m+3/2)] (m≥0).
In particular R_0=2/π. For m≥1 standard Stirling expansion (or central second difference of log Γ at m+1 by asymptotics of trigamma) gives
   log R_m=−1/(4m)+O(m^{−2}).
Thus the exact positive finite constant
   C_D = 2^{1/4} (2/π) ∏_{m=1}^∞ [R_m(1+1/m)^{1/4}]      (5)
exists (absolute convergence of logs), and
   D̃_n ∼ C_D n^{−1/4}.                                    (6)
Indeed with M=floor((n−1)/2), D̃_n=R_0∏_{m=1}^M R_m; multiply by (M+1)^{1/4} telescopes the factors (1+1/m)^{1/4}, and (M+1)/n→1/2.

For all n use one infinite independent sequence (k_j) with these densities. With m_j=floor((j−1)/2), density is proportional to (1−k²)^{m_j} if j is odd and (1+k)(1−k²)^{m_j} if even. Beta integrals yield
  E k_j²=1/(2m_j+3) ≤1/j,
  E k_j=0 (j odd), 1/(j+1) (j even).
Thus ∑_{j≤n} k_j²=O_p(log n) by expectation and Markov. Moreover √n k_n ⇒ Z~N(0,1): scaled even density factor 1+x/√n→1, m_n/n→1/2, (1−x²/n)^{m_n}→e^{−x²/2}, dominated by 2e^{−c x²} for large n on |x|<√n, and the integrated normalization converges by dominated convergence. In particular k_n=O_p(n^{-1/2}).

## 5. The key Schur power sum: convergent random correction

Write the first two nonleading coefficients of q_j as A_j, B_j (B_1=0); power sum S_j=Σ_{w:q_j(w)=0} w² = A_j²−2 B_j, with S_1=k_1². Roots counted with multiplicity; real coefficients imply S_j real, |S_j|≤j. Put k_0=1. By (4), for j≥2,
 A_j=A_{j−1}+k_j k_{j−1}.
For j≥3 the coefficient of z in q_{j−1} is k_{j−2}+k_{j−1} A_{j−2}, so
 B_j=B_{j−1}+k_j(k_{j−2}+k_{j−1}A_{j−2}).
Subtracting gives
 S_j−S_{j−1}=−2 k_j k_{j−2}(1−k_{j−1}²)+k_j² k_{j−1}²
                  =:D_j.                                 (7)
For j=2, q_2=z²+k_1(1+k_2)z+k_2 gives same formula with k_0=1. This identity immediately bounds
 |S_n|≤1+3Σ_{j=1}^n k_j² (or any larger absolute constant), since for j≥2, |D_j|≤2|k_j k_{j−2}|+k_j²≤2k_j²+k_{j−2}².

More strongly, for j≥3, E D_j=O(j^{−2}) and E D_j²=O(j^{−2}). The first follows by independence and E k_j,E k_{j−2}=O(1/j), E k_j² E k_{j−1}²=O(j^{−2}); the second by boundedness and E k_j² E k_{j−2}² plus E k_j² E k_{j−1}². Each D_j is bounded in absolute value by 3. The variables for j in any fixed residue class modulo 3 are independent because they use disjoint triples of k coordinates. Therefore each residue-class series of centered D_j converges a.s. and in L² by summable variances (standard convergence theorem for independent centered variables); means are absolutely summable. We obtain
   S_n → S_∞ := k_1²+Σ_{j=2}^∞ D_j     a.s. and in L².      (8)
For every fixed t real, uniform E exp(t D_j)≤1+O_t(j^{−2}) for j≥3 by bounded Taylor remainder using signed mean and second moment. Within each residue class independence bounds exponential moments of partial sums by a convergent product; Hölder across the three residue classes (power 3), multiplying by bounded k_1², shows
   sup_n E exp(t |S_n|)<∞ for every fixed t≥0.              (9)
Here exp(t|x|)≤exp(tx)+exp(−tx). Fatou gives E exp(t|S∞|)<∞ for every t≥0. In particular E exp(−S∞/4) is finite strictly positive.

Joint convergence: (S_n,√n k_n)⇒(S∞,Z), where Z independent of S∞. For a fixed m, S_m independent of k_n when n>m, and √n k_n⇒Z. Uniform approximation in probability of S_n by S_m for all sufficiently large n as m→∞ follows from a.s. convergence (or L² tail). This proves joint weak convergence by the standard converging-together argument for bounded uniformly continuous test functions. Squaring gives (S_n,n k_n²)⇒(S∞,Z²).

## 6. Hilbert norm as Fourier integral of bounded-summand probability law

Under (3), write q_n roots w_1,...,w_n. Cayley inverse gives the normalized factorization
 P_0(z)=∏_{i=1}^n [(1+w_i)+(1−w_i)z]/2.
For real root w∈(−1,1), this is a Bernoulli generating polynomial with variance (1−w²)/4. A conjugate pair w, bar w gives a degree-two probability generating polynomial with coefficients
 [|1+w|²/4, (1−|w|²)/2, |1−w|²/4], all nonnegative summing to one, and variance (1−Re w²)/2 (direct mean 1−Re w and second moment (3+|w|²−4Re w)/2). Consequently polynomial P_0 is the probability generating function of a sum of independent variables X_i, one per real root or conjugate pair, each supported in {0,1,2}, with total variance
    V=(n−S_n)/4,  0≤V≤n/2.                              (10)
In the uniform D_n law V/n→1/4 in probability (indeed a.s. along this coupling). Further P_0(−1)=(-1)^n q_n(0)=(-1)^n k_n.

By Parseval,
   ||P_0||_2²=(1/(2π))∫_{−π}^π |P_0(e^{it})|² dt.          (11)
For each factor with generating weights p_a,
  1−|E e^{itX_i}|²=2Σ_{a<b} p_a p_b[1−cos((a−b)t)]
      ≥ Var(X_i) sin²t.
Indeed 2(1−cos t)≥sin²t and 2(1−cos2t)=4sin²t; variance equals Σ_{a<b}(a−b)² p_a p_b. Multiplication and 1−u≤e^{−u} imply the uniform bound
    |P_0(e^{it})|² ≤ exp(−V sin²t).                        (12)
The two possible contributions to (11) are near 0 and π (the latter combines both endpoints modulo 2π). They are BOTH relevant at relative order 1/n. We compute both.

## 7. A deterministic small-z reflection estimate and the fourth power sum

We need control of q_n near zero and of the fourth root power sum T_n=Σw_i⁴. Use A_j(z)=q_j^*(z), B_j(z)=q_j(z) in this section only (different from scalar coefficient notation in §5). A_0=B_0=1. Recursion (4) gives
   B_{j−1}(z)=z^{j−1}+ Σ_{i=1}^{j−1} z^{j−1−i} k_i A_{i−1}(z).
For |z|≤r<1, put M_{j−1}(z)=max_{0≤i≤j−1}|A_i(z)|≥1. Then
 |A_j(z)−A_{j−1}(z)|≤ M_{j−1}(z)d_j(r),
 d_j(r)=r^j |k_j|+ r Σ_{i<j}r^{j−1−i}|k_i k_j|.
Thus M_j≤M_{j−1}(1+d_j), and telescoping gives the deterministic uniform bound
  sup_{|z|≤r, j≤n}|A_j(z)−1|
       ≤ exp(Σ_{j=1}^n d_j(r))−1
       ≤ exp[(r/(1−r))(1+Σ_{j=1}^n k_j²)]−1.              (13)
For the last inequality use |k|≤1 for the geometric first term, 2|k_i k_j|≤k_i²+k_j², sum the geometric series in each index for the second. No probability input in (13).

Fix r=1/2. A_n(z)=∏_i(1−w_i z) is nonzero for |z|<1. Its analytic logarithm f_n(z)=log A_n(z), normalized f_n(0)=0, thus satisfies on |z|≤r
    Re f_n(z)≤(r/(1−r))(1+Σ k_j²)=:L_n.
If f_n=Σ c_ell z^ell, harmonic mean zero on |z|=r and nonnegativity of L_n−Re f_n give |c_ell|r^ell≤2 L_n: use the Fourier coefficient identity c_ell r^ell=(1/π)∫ Re f_n(r e^{iθ}) e^{−i ell θ}dθ, subtract constant L_n, and bound by integral of its nonnegative difference, equal 2πL_n. Since c_ell=−Σ_i w_i^ell/ell by log product, for ell=4 this proves
   |T_n| ≤ C(1+Σ_{j≤n} k_j²) = O_p(log n).                (14)

For the shrinking disk choose M_n=√(100π² log n) (for n≥2), r_n=M_n/√n. From Σk²=O_p(log n), (13) gives
  sup_{j≤n, |z|≤r_n}|A_j(z)−1|=o_p(1).
Using the unrolled B_{n−1} and k_{n−1}=O_p(n^{−1/2}),
  sup_{|z|≤r_n}|B_{n−1}(z)|
        ≤ r_n^{n−1}+(|k_{n−1}|+r_n/(1−r_n)) max_{i≤n−2,|z|≤r_n}|A_i(z)|
        =O_p(r_n+n^{−1/2}).
Therefore B_n(z)=z B_{n−1}(z)+k_n A_{n−1}(z) implies
    sup_{|z|≤r_n} |q_n(z)−k_n| = o_p(n^{−1/2}),          (15)
since r_n²=O(log n/n)=o(n^{-1/2}), k_n=O_p(n^{-1/2}). In particular |q_n(z)|²=k_n²+o_p(1/n) uniformly in that shrinking disk. This controls the subtle near-π term at its exact relative 1/n scale; mere convergence in probability of norm at leading order would not suffice for the exponent n in (3).

## 8. Two-saddle Fourier expansion through relative 1/n

At the origin write t=s/√n and u=tan(t/2). The factorization in §6 gives
  P_0(e^{it}) = e^{int/2} cos(t/2)^n ∏(1−i w_i u).
Conjugate symmetry makes all root power sums real, so odd powers vanish from real part of logarithm. Uniformly |t|≤M_n/√n,
 log |P_0(e^{it})|²
   = 2n log cos(t/2) + S_n u² − (T_n/2)u⁴ + O(n|u|⁶)
   = −n t²/4 − n t⁴/96 + S_n t²/4
       + O(n t⁶+(|S_n|+|T_n|)t⁴).
Remainder follows from absolutely convergent log series, \|w_i\|<1, |u|→0, and Taylor expansions of cos/tan. Because S_n=O_p(1), T_n=O_p(log n), M_n=O(√log n), remainder uniform o_p(1/n) in |s|≤M_n. Consequently
  |P_0(e^{is/√n})|²
    = e^{−s²/4}[1+(S_n s²/4−s⁴/96)/n + o_p(1/n)]        (16)
uniformly there. Indeed the correction inside exponent is O_p((log n)^2/n); its squared Taylor remainder is o_p(1/n).

For |t|≤π/2, |sin t|≥2|t|/π. On event V≥n/8 (probability→1 by S_n=O_p(1)), (12) bounds |P_0|² by exp(−n t²/(2π²)). Thus the part M_n/√n≤|t|≤π/2 has integral o(n^{-3/2}) uniformly on this event, by Gaussian tail with chosen large 100π² factor. Integrating (16), extending s to R with negligible Gaussian tails for polynomial terms, and using moments of density proportional e^{−s²/4} (mean 0, second 2, fourth 12), gives the t≈0 contribution to (11):
 (1/√(π n)) [1+(S_n/2−1/8)/n+o_p(1/n)].                 (17)
All constants: (2π√n)^{-1}∫ e^{−s²/4}ds=1/√(π n).

At π combine the endpoint neighborhoods modulo 2π, and write θ=π+t, |t|≤π/2. By Cayley inverse:
   |P_0(e^{i(π+t)})|²=cos(t/2)^{2n}|q_n(i tan(t/2))|².
On |t|≤M_n/√n the q_n factor is k_n²+o_p(1/n) by (15). Also ∫ cos(t/2)^{2n}dt over this neighborhood is (2√π/√n)(1+o(1)), either by dominated convergence after t=s/√n or elementary Laplace expansion. Because k_n²=O_p(1/n), after the 1/(2π) factor this contribution is
    (1/√(π n))[k_n²+o_p(1/n)].                            (18)
Outside the shrinking neighborhood but within |t|≤π/2 the same bound (12) with sin(π+t)²=sin²t shows integral o_p(n^{-3/2}). Adding (17), (18):
    √(π n)||P_0||_2²
       =1+[S_n/2−1/8+n k_n²]/n+o_p(1/n).                 (19)

## 9. Uniform integrability under the growing exponent

Set W_n=[√(πn)||P_0||_2²]^{−(n+1)/2}; then (19), §5 joint convergence and Taylor log give
  W_n ⇒ exp(1/16−S∞/4−Z²/2).                              (20)
This alone does not establish expectation asymptotics; we give a uniform deterministic lower bound on norm + exponential moment (9).

For a factor X supported {0,1,2}, log |E e^{itX}|²=−Var(X)t²+O(t⁴) uniformly over all probability weights and |t|≤δ for any fixed sufficiently small absolute δ (cosine Taylor, then log around 1, each bound uniform since |X|≤2). There are at most n factors, so
 |P_0(e^{it})|² ≥ exp(−Vt²−C n t⁴), |t|≤δ.
If V≥n/8, integration and e^{−u}≥1−u imply
 ||P_0||_2²
    ≥(1/(2π))∫_{−δ}^δ e^{−Vt²}(1−C n t⁴)dt
    ≥ (1−C_1/n)/(2√(π V)).                              (21)
For the last inequality, subtract the Gaussian tail outside δ (relative O(e^{-cV})) and use ∫ t⁴e^{−Vt²}dt /∫ e^{−Vt²}dt = 3/(4V²), so relative cost C n/V²≤C'/n. Negative values of (1−C n t⁴) cause no issue because it's a lower bound; the displayed inequality follows by replacing only the positive Gaussian term by full integral minus its tail and the subtracted nonnegative t⁴ term by its full integral. For V<n/8, the exact exponential lower bound remains true with V replaced by n/8, so the same derivation yields (21) with n/8. Thus for all sufficiently large n, if V<n/8 then √(πn)||P_0||²≥√2(1−C/n)>1 and W_n≤1. If V≥n/8 then
 W_n≤(1−C_1/n)^{−(n+1)/2}(4V/n)^{(n+1)/4}
      ≤ C exp[−(n+1)S_n/(4n)] ≤ C' exp(−S_n/4),          (22)
using (10), log(1−S_n/n)≤−S_n/n, and |S_n|≤n. Combine W_n≤C''(1+exp(−S_n/4)); (9) yields e.g. sup_n E W_n²<∞ (finitely many earlier n finite by compact coefficient normalization ||P0||≥1/√(n+1)). Therefore W_n uniformly integrable. This resolves the exponential tilt issue directly, stronger than an upper-tail large-deviations bound.

Take expectation in (20), use independence and ∫ Gaussian e^{−Z²/2}=1/√2:
    E W_n → C_* := (e^{1/16}/√2) E e^{−S∞/4},             (23)
a finite positive constant, explicitly computable as a convergent limit over independent beta-derived parameters, no simulations claimed.

Since ||P_0||_2^{−(n+1)}=(π n)^{(n+1)/4} W_n, (3), (6), and (23) give
 p_n ∼ 2^{−n(n+1)/2} C_D n^{−1/4} (π n)^{(n+1)/4} C_*
     = C 2^{−n(n+1)/2}(π n)^{n/4},
 where C = π^{1/4} C_D (e^{1/16}/√2) E exp(−S∞/4).
This proves (1), (2). Note deterministic C_D includes R_0=2/π and factor 2^{1/4}; β-based Schur-volume formula is classical, while this LLT/root-power-series correction is the novel mechanism relative to screened literature.

## 10. Known LDP, exact scope and priority

Butez, "Large deviations for the empirical measure of random polynomials: revisit of the Zeitouni–Zelditch theorem", arXiv:1509.09136 (2015), extends the Gaussian Kac empirical zero LDP to real coefficients. Butez–Zeitouni, "Universal large deviations for Kac polynomials", arXiv:1607.02392 (2016), gives broader coefficient laws and explicit rate I_R=I_C/2 on conjugation-symmetric empirical measures. Formally optimizing that rate on the closed left half-plane gives the leading log2/2 constant: on the left half-plane for conjugation-symmetric μ, logarithmic potential on the unit circle is maximized at z=1. For a conjugate pair w=x+iy (x≤0), bar w, squared product of distances at e^{it} is (1+|w|²−2x cos t)^2−4y² sin²t≤(1+|w|²−2x)^2, with same elementary inequality for real w. Cayley v=(w+1)/(w−1) sends left half-plane to disk and satisfies |v−v'|=2|w−w'|/(|w−1||w'−1|). For compactly supported finite-energy μ this rewrites rate as I_R=(log2−logarithmic energy of pushforward)/2, optimized by disk boundary uniform energy 0 (approximated by radii r<1, then invert). This is a genuine close prior for the leading n² constant. However the empirical-measure weak LDP does not by itself supply a lower bound for the event ALL roots in the open left half-plane (support restriction not weakly open), nor the n log n, n and constant corrections or multiplicative equivalent above. No novelty claim for general LDP or the Schur/Routh algebra.

Primary citations:
- Gasull arXiv:2012.02524v1, §5 / Problem 21, physical p22, DOI 10.1007/s40324-021-00244-3.
- Cima–Gasull–Mañosa arXiv:1904.05725v1, and EJQTDE2021 primary above, pp16–17, exact low-degree probabilities/comparison and bound.
- Fam–Meditch 1978, IEEE TAC 23:3, 454–458, classical reflection parameterization.
- Fam, 1989, exact Schur coefficient volume, DOI 10.1109/ISCAS.1989.100711, author institutional record https://researchconnect.buffalo.edu/en/publications/volume-of-the-coefficient-space-stability-domain-of-monic-polynom/; also explicit recursive formula reproduced in Tempo–Calafiore–Dabbene 2004 §6.3 Ex6.10, pp80–81 (not new).
- Butez arXiv:1509.09136 and Butez–Zeitouni arXiv:1607.02392 direct LDP.

Actual priority gates 17:32–17:42 UTC Dec26: before serious attempt direct MNS main README 831427 chars no Gasull, source IDs, Hurwitz random probability; subsequent fresh current main 833151 chars no same terms. Direct full Left to Solve 93,104 solved rows, 39,616,084 chars, searched Gasull/2012.02524/1904.05725/Hurwitz random Gaussian probability regex, no hits. Formal Conjectures main recursive tree 881003 chars, no same. Direct ProbXiv search q=Gasull gives 31 records; exact https://probxiv.com/problems/random-linear-differential-equations-unsolvedmath-2 (API slug random-linear-differential-equations-unsolvedmath-2, status open, 0 attempts/0 reviews/0 human posts/0 machine reviews, no hidden comments indicated). Indexed aiXiv, Zenodo, EulerSolve, ProbXiv and LTS exact author/problem/keyword searches negative; primary and related topics broadly searched. No exact completed prior or same subleading formula identified. Butez LDP and hence prior leading rate surfaced after the independent Routh monotonicity idea and during asymptotic development; Fam volume formula prior looked up after deriving the recursion, expressly not a new formula. The adjacent source problems are not addressed.

Independent root-agent mathematical review passed the source scope, exact Cayley determinant and Gaussian Jacobian, independent Schur beta law and volume product, summable mod-three increments, both saddles through relative order 1/n, weighted norm lower bound, and uniform integrability. The review does not constitute human or formal verification. Fresh direct priority check at 17:51 UTC: MathNotSlop main README (833,151 characters) and the full Left to Solve API (93,144 solved rows) had no exact hits. ProbXiv's exact Gasull problem was marked open with zero attempts, reviews, or human posts. Formal Conjectures direct tree recheck returned HTTP 403; the earlier successful tree screen was negative. Indexed aiXiv, Zenodo, EulerSolve, IsItSolved, and literature exact searches returned no completed answer. This is evidence from the checked sources, not a proof of firstness.
