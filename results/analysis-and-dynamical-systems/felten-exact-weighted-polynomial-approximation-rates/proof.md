# Exact characterization of Felten's weighted algebraic approximation rates (1996)

Status: complete proof; independent mathematical review passed. One main exact question (the final Eq. (23) open problem), with the preceding Bernstein question and joint Jackson–Bernstein characterization explained separately. Do not claim necessity of the Jackson inequality alone in the absence of the Bernstein lower bound.

Primary: Michael Felten, "A smoothness concept for weighted L^p spaces on [-1,1]", Acta Sci. Math. (Szeged) 62 (1996), 217–230, received Jan. 26, 1996. Official primary PDF https://acta.hu/download.phtml?id=2359 ; printed §4 pp. 229–230, https://acta.hu/download.phtml?id=2359#page=13 and #page=14. The source takes 1≤p<∞, φ increasing odd AC on [-1,1] with derivative w>0 a.e. (even integrable), φ(0)=0, l=φ(1)>0. It defines mass-coordinate reflected 4l-periodic inverse φ^{-1} (2), a⊕b=φ^{-1}(φ(a)+φ(b)) (3), ω_φ(f;δ)_p=sup_{|h|≤δ} ||f(·⊕h)−f||_{p,φ} (Def.1), Df=f'/w. E_n is best algebraic polynomial approximation of degree ≤n in L^p(w dx). Source Eq. (23) is E_n(f)=O(n^{-α}) iff ω_φ(f;δ)_p=O(δ^α), 0<α<1, already proved there for φ=arcsin; asks about general weights and states on p. 230 that this equivalence is still open for general weighted spaces. Preceding p. 229 asks the direct inequality E_n(f)≤C_1 n^{-1}||Df|| (AC f) and inverse Eq. (24) ||Dp_n||≤C_2 n||p_n||. Source already notes Eq. (24) and Eq. (23) fail for w=1. Our theorem gives the full exact weight classification.

Theorem. For any one fixed p∈[1,∞) and one fixed α∈(0,1), Eq. (23) holds for every f∈L^p(w dx) if and only if there are 0<c≤C<∞ such that
    c ≤ w(x) sqrt(1−x²) ≤ C a.e.
Thus the same weights work for every p,α. Moreover Eq. (24) alone holds iff the lower bound holds; the direct and inverse inequalities jointly hold iff both bounds hold. The upper bound alone suffices for the direct inequality; it is also necessary whenever the lower bound holds. For w(x)√(1−x²) unbounded above but bounded below, the direct inequality fails. No classification of direct inequality alone for arbitrary w tending to zero is asserted.

Proof:
Set x=cos θ, 0<θ<π, v(θ)=w(cos θ)sin θ, extend v evenly and 2π-periodically. It is positive finite a.e. and integrable. F(θ)=f(cos θ) gives even periodic functions; polynomial space corresponds exactly to cos-polynomials. On full circle the L^p(v dθ) norms differ from source by the common factor 2^{1/p}, harmless. For AC f, source ||Df||_p equals (up to same factor) ||F'||_{L^p(v^{1−p} dθ)}. In the s=φ(x) coordinate source has ordinary Lebesgue norm on [-l,l], reflection at endpoints and periodic extension; D is derivative in s. A translation of a reflected function covers each interior point at most twice, so
    ω_φ(f;δ)≤K_p min(||f||_p, φ(δ)||Df||_p)
for AC f with finite D norm, and first bound for all f. These estimates also follow directly from the source Thm. 6 and shift bound (19). When φ(δ)≍δ, one obtains
    ||f||_p + sup_{δ≤1} δ^{-α}ω_φ(f;δ) ≤ K(||f||_p + ||f||_p^{1−α}||Df||_p^α).   (A)

1. Suppose Eq. (23) holds for every f at the fixed p and α. The two norms
    A(f)=||f||_p+sup_{n≥1} n^α E_n(f), 
    B(f)=||f||_p+sup_{0<δ≤1} δ^{-α}ω_φ(f;δ)
define Banach spaces on their finite domains. Completeness follows by L^p convergence and continuity of each E_n and each bounded shift. Their sets coincide by Eq. (23); the identity has closed graph by continuous inclusions into L^p. Hence A≍B, with uniform constants.

2. Obtain two-sided comparability of φ near 0. For fixed real c_0>0 and any fixed algebraic polynomial Q, put f_n(x)=Q(x)T_n(x), T_n(cos θ)=cos(nθ). Its degree is n+deg Q, so A(f_n)≤(1+(n+deg Q)^α)||f_n||_p. Write θ=arccos φ^{-1}(s). This decreasing function is differentiable a.e. with derivative −1/v(θ), by change of variable for positive AC monotone maps (indeed its inverse is AC and v>0 a.e.). For h_n=c_0/n, for a.e. s in (-l,l) there is no reflection for sufficiently large n and n(θ(s+h_n)−θ(s))→−c_0/v(θ(s)). Dominated convergence reduces the shift difference to the corresponding sinusoid with that measurable phase/amplitude. Consequently,
    ||f_n(·⊕φ^{-1}(c_0/n))−f_n||_p^p
       → 2^p κ_p ∫_0^π |Q(cos θ)|^p |sin(c_0/(2v(θ)))|^p v(θ)dθ,   (B)
and ||f_n||_p^p→κ_p∫_0^π |Q(cos θ)|^p v(θ)dθ, where κ_p=(2π)^{-1}∫_0^{2π}|cos t|^p dt. For rigor, the reflected endpoint strip shrinks to zero s measure and all functions are bounded; differentiate phase at a.e. fixed s and apply dominated convergence to the error. The averaging statement for a measurable phase is obtained by uniformly approximating the continuous periodic function |sin|^p or |cos|^p by finite Fourier sums; each nonconstant Fourier term integrates to zero by the Riemann–Lebesgue lemma against its integrable amplitude, even when that amplitude contains a measurable phase.

For Q=1 choose c_0 with positive limit in (B) (such c_0 exists by Fubini since v positive finite a.e.). From B(f_n)≤K A(f_n), infer δ_n=φ^{-1}(c_0/n)≥k/n. Monotonicity then gives φ(δ)≤Kδ for all small δ (and all δ≤1 with changed constant).

For the reverse bound use finite-dimensional widths, not a regularity assumption on φ. Partition s∈[-l,l] into n+2 equal intervals and use the span H_n of one continuous piecewise linear triangular tent vanishing at each cell's endpoints. Disjoint supports imply a norm-one projection on H_n: on each cell use a norming functional for its normalized tent, valid also in L^1. Every g∈H_n has ||∂_s g||_p≤Kn||g||_p. The projection of the n+1-dimensional polynomial space has dimension at most n+1, so a norm-one g_n∈H_n has distance exactly 1 from this projected space (use a normalized annihilating functional attaining its norm in finite dimension). Contractivity implies E_n(g_n)≥1 in original mass-coordinate norm. Hence A(g_n)≥n^α. Its B norm is at most K(1+sup_{δ≤1} δ^{-α} min(1,nφ(δ))). A≤KB implies this supremum is bounded below by a positive constant times n^α for large n.

If φ(r_j)/r_j=ε_j→0 (r_j↓0), choose n_j=floor((r_j sqrt ε_j)^{-1}). For δ≤r_j, nφ(δ)≤min(K nδ,n ε_j r_j), giving δ^{-α} min(1,nφ(δ))≤(Kn)^α(n ε_j r_j)^{1−α}. For δ≥r_j the bound is r_j^{-α}. Dividing both by n^α gives O(ε_j^{(1−α)/2}) and O(ε_j^{α/2}), respectively, contradiction. Thus φ(δ)≍δ, as needed.

3. Lower bound on v. Now apply (B) with arbitrary Q and arbitrary fixed c_0>0; δ_n≲c_0/n. From B≤KA and the norm limits, with constants independent of Q,c_0, obtain
    ∫|Q(cos θ)|^p |sin(c_0/(2v(θ)))|^p v dθ ≤ K c_0^{αp}∫|Q(cos θ)|^p v dθ.
By uniform density of polynomials in continuous functions on [-1,1], and regularity of the finite measure v dθ, this yields |sin(c_0/(2v))|≤K' c_0^α a.e. for each c_0. Intersect the full-measure sets for positive rational c_0; extend to every c_0 by continuity and substitute c_0=π v(θ). Then 1≤K'π^α v(θ)^α, proving v≥c>0 a.e.

4. Upper bound on v by high-pass outer-function duality. This step works also at p=1 (plain polynomial localization of an L^∞ dual test would not suffice). Work on the full circle. For a real positive bounded even a(θ) bounded away from zero choose the Hardy outer analytic function
    H(z)=exp{ (1/(2π))∫_{−π}^π [(e^{it}+z)/(e^{it}−z)] log a(t)dt }.
Its boundary values have |H|=a, and symmetry H(−θ)=conj H(θ), with no negative Fourier modes. These standard properties also follow from Poisson integral plus harmonic conjugate: log a∈L^∞⊂L², its harmonic conjugate has L² radial convergence by the Fourier multiplier; along a subsequence exponent converges a.e., and the exponentials are uniformly bounded by ||a||∞ since their real logarithm is the Poisson extension. Dominated convergence gives the boundary Fourier support/symmetry and modulus.

Let R_n(θ)=Re(e^{2inθ}H(θ)). This real even high-pass function is orthogonal in dθ to all cos-polynomials of degree ≤n (its frequencies are ≥2n or ≤−2n). With p'=conjugate p, let D_a=||a/v||_{L^{p'}(v dθ)}, using essential supremum for p=1. This is finite since v≥c, a bounded, v integrable. The dual bound for every F is
    E_n(F)_{p,v} ≥ |∫ F R_n dθ| / D_a.
For a fixed complex trigonometric polynomial b with b(−θ)=conj b(θ), put F_n=Re(e^{2inθ}b(θ)), real even and hence algebraic polynomial in x. Then
    ∫ F_n R_n dθ → (1/2) Re∫ b conj H dθ
by Riemann–Lebesgue (indeed high-high same-sign term has vanishing zero mode eventually).
With c_p=κ_p^{1/p},
    ||F_n||_{p,v} → c_p ||b||_{p,v},
    n^{-1}||DF_n||_{p,v} → 2 c_p ||b||_{p,v^{1−p}}.
Both follow by the same measurable-phase averaging; derivative of b divided by n tends to 0 in L^p(v^{1−p}) since v≥c. Note p=1 gives v^{1−p}=1. Equation (A) and A≤KB show, after dividing the n^α E_n bound by n^α and passing to limit, that
    |Re∫ b conj H| / D_a ≤ K ||b||_{p,v}^{1−α} ||b||_{p,v^{1−p}}^α.   (C)
Constants depend only on equivalence constants, p, α, not a,b. The term ||F_n||/n^α vanishes. By density of trigonometric polynomials in L^p((v+v^{1−p})dθ), (C) extends to bounded measurable b with the same symmetry (symmetrize approximants). The linear pairing passes to the limit because a is bounded and v≥c, so L^p(v) controls unweighted L^1.

Choose an arbitrary positive-measure symmetric E with v bounded on E, a=v1_E+ε (ε>0). Set b=1_E H/|H|. This has the required symmetry and is bounded, even though H itself depends on ε; (C) is uniform. As ε↓0, numerator ∫_E a→m_E=∫_E v, dual norm D_a→m_E^{1/p'} for 1<p<∞ (dominated convergence using v≥c), and for p=1 D_a→1 because a/v≤1+ε/c and equals 1+ε/v on E. Meanwhile ||b||_{p,v}=m_E^{1/p}, ||b||_{p,v^{1−p}}=(∫_E v^{1−p})^{1/p}. Thus
    m_E ≤ K^{p/α} ∫_E v^{1−p} dθ.
Taking E={M≤v≤2M} (even) for any M with positive-measure level band yields M^p≤K^{p/α}. Since v is finite a.e., unbounded v would have arbitrarily large positive-measure bands. Thus v is essentially bounded above.

5. Sufficiency. If c≤v≤C, then source φ(δ)≍δ (since w(x) comparable to (1−x²)^{-1/2}). Ordinary trigonometric Jackson inequality E_n^{unw}(F)_p≤K_p n^{-1}||F'||_p for AC F and ordinary Bernstein ||P'||_p≤n||P||_p transfer by comparability to source direct and inverse inequalities (even approximants by symmetrization). To pass to rates, the author's Steklov bound Thm. 5 (or mass-coordinate averaging) gives g with ||f−g||≤ω_φ(f;δ), ||Dg||≤ω_φ(f;δ)/φ(δ). Apply direct inequality at δ=1/n to obtain E_n≤K ω_φ(f;1/n). Conversely if E_n=O(n^{-α}), take best dyadic polynomial approximants P_{2^j}; their successive differences have norm O(2^{-αj}), derivative norm O(2^{(1−α)j}) by inverse inequality. For 2^{-J−1}<δ≤2^{-J}, sum the shift differences up to J using derivative bound Kδ and the remainder using bounded shifts and approximation error; gives O(δ Σ_{j≤J}2^{(1−α)j}+2^{-αJ})=O(δ^α). This proves Eq. (23).

6. Exact Bernstein criterion. Suppose ||DP_n||≤C_2 n||P_n|| for every polynomial. Testing x shows ∫_0^π sin^p θ v^{1−p} dθ<∞, so the weighted derivative of every fixed polynomial Q(cos θ) has finite norm. Apply to Q(cos θ)cos(nθ) of degree n+deg Q, divide by n, and subtract derivative term of Q via triangle inequality. The limit inequality
    ∫ |Q(cos θ)|^p v^{1−p} dθ ≤ C_2^p∫|Q(cos θ)|^p v dθ
uses Riemann–Lebesgue averaging, first truncate the reciprocal weight to finite integrable weights and then use monotone convergence, so it remains valid even when v^{1−p} was initially nonintegrable. Q=1 proves its integrability; polynomial density then gives pointwise v^{1−p}≤C_2^p v, i.e. v≥1/C_2. Conversely v≥c implies ||DP||_{p,v}=||P'_θ||_{p,v^{1−p}}≤c^{(1−p)/p}||P'_θ||_{p,unw}≤ n c^{-1}||P||_{p,v} by ordinary Bernstein. For p=1 the exponent is zero, still valid.

7. Joint Jackson–Bernstein criterion and direct scope. Upper bound v≤C alone gives the direct inequality by ordinary Jackson and the identity of derivative weights, since ||F'||_{unw}≤C^{(p−1)/p}||F'||_{v^{1−p}}, ||·||_{v}≤C^{1/p}||·||_{unw}. If direct holds and v≥c, repeat step 4, replacing A≤KB and (A) by E_n(F_n)≤C n^{-1}||DF_n||, so (C) holds with exponent α=1 and no need φ comparability. The same choice of E,a,b yields m_E≤K^p ∫_E v^{1−p}, hence v≤C'. Consequently both inequalities hold exactly for the two-sided weight class. In particular any even v≥1 integrable but unbounded (e.g. 1+|θ−π/2|^{-1/2} on (0,π)) refutes universal direct estimates. Source's known w=1 counterexample has v=sin θ and excludes universal inverse/rate results; explicit negative alone was already known, our contribution is the full necessary/sufficient weight criterion. Direct inequality without simultaneous lower bound remains outside the proof.

## Related Work

source references classical Butzer–Scherer 1969 direct/converse and Felten's own earlier Chebyshev case (published JAT 89 (1997) 1–26). Felten's later paper "Strong Converse Inequalities for Averages in Weighted L^p Spaces on [-1,1]", Canad. J. Math. 51 (1999), DOI 10.4153/CJM-1999-025-7, https://www.cambridge.org/core/services/aop-cambridge-core/content/view/8AF55DAFE4D70410C682D48855568B3E/S0008414X00007252a.pdf/strong_converse_inequalities_for_averages_in_weighted_l_p_spaces_on_11.pdf, treats general reflected averages and K-functionals; intro pp. 548–549 explicitly connects only the arcsin measure with best approximation by algebraic polynomials. Searched exact title/author, weighted algebraic modulus polynomial rate/Bernstein terms, later cited papers; no exact later full weight classification found. Do not claim absolute priority. Main README SHA 4dd5e851dddc7514aaa0359a282b35f76a3df889 exact/semantic zero. Live official https://lefttosolve.com/api/solved 87,672 rows, exact regex Felten|algebraic modulus of smoothness|acta.hu/download.phtml.id=2359|A smoothness concept for weighted = zero matching rows. 

## AI Usage

OpenAI Dot located the questions and developed the characterization.

## AI Reviewers

A separate independent AI mathematical review verified the exact primary equations, closed-graph and tent-width argument, high-frequency shift, outer-function duality including p=1, and direct/inverse classification. No human, external referee or Lean verification claimed.
