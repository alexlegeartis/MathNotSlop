# The low-p Fourier–Neumann limit and its exact integrability obstructions (2009)

## Exact original source and priority

Óscar Ciaurri and Juan Luis Varona, *The surprising almost everywhere convergence of Fourier–Neumann series*, J. Comput. Appl. Math. 233(3):663–666, 1 Dec 2009, DOI [10.1016/j.cam.2009.02.033](https://doi.org/10.1016/j.cam.2009.02.033), publisher [full record](https://www.sciencedirect.com/science/article/pii/S0377042709001095). Authors' complete manuscript, explicitly identified therein as the published JCAM paper, [PDF p.5 final Open question](https://citeseerx.ist.psu.edu/document?doi=d35a4ea666668cb7753a0ea0cef3ab9b3a893c18&repid=rep1&type=pdf#page=5), is fully indexed with equations and exact original wording. The final typeset journal PDF was not independently inspected. Author version p.5 clearly asks, in the final paragraph, pointwise limit identification for 1<p≤p0(α): "But, what is g(x)?" It states that all coefficients exist and Lemma 2 ensures pointwise convergence, but that the bounded multiplier Mα:Lp→Lp no longer exists in that range.

The prior article defines dμ_α(x)=x^(2α+1) dx, α≥−1/2,
j_n^α(x)=√[2(α+2n+1)] J_{α+2n+1}(x)x^(−α−1),
c_n(f)=∫ f j_n dμ, S_n f=Σ_{j≤n}c_j(f)j_j. Its p0=4(α+1)/(2α+3), p1=4(α+1)/(2α+1), with p1=∞ at α=−1/2. Modified Hankel transform H_α f(ξ)=∫ f(y)(ξy)^−α J_α(ξy) dμ_α(y), an involutive unitary on L²(dμ). Equation (2) identifies the transformed j_n with Jacobi polynomials times χ_[0,1], yielding the L² projection M_α=H_α χ_[0,1] H_α. These facts, existence of the pointwise limit by original Lemma 2, and polynomial-order norm estimates in original Lemma 1 are credited throughout.

Earlier and related work: Varona 1994, *Fourier series of functions whose Hankel transform is supported on [0,1]*, Constr. Approx. 10:65–75, and Ciaurri–Guadalupe–Pérez–Varona 1999, JMAA236:125–147, DOI10.1006/jmaa.1999.6442, already analyze mean convergence and Bessel projection/Hilbert kernel methods. Ciaurri–Stempak–Varona 2005, *Mean Cesàro-type summability of Fourier-Neumann series*, Studia Sci. Math. Hung.42:413–430, original 2009 source explicitly credits its bounded projection-range convergence. Ciaurri et al 2003 *Weak behaviour of Fourier–Neumann series*, DOI10.1017/S0017089502001039 and corrigendum 10.1017/S001708950300911X, characterize weak/restricted weak partial sums at endpoints, distinct from individual Lp membership of the limit below the bounded multiplier range. Abreu–Ciaurri–Varona 2009/2012 arXiv0909.0067, DOI10.1016/j.exmath.2011.08.001, full author PDF https://investigacion.unirioja.es/documentos/5bbc683bb750603269e80512/f/6297b328452cef25807f7ee5.pdf, Section4.3 gives Fourier–Neumann expansions for functions already in the generalized Paley–Wiener space, not the limit for arbitrary low-p input. No exact all-input low-p identification or full dyadic moment classification was located. The kernel identity itself is classical, and the original question's identification follows by a relatively short density argument; the strongest contribution is the full obstruction classification including all integer critical indices. No absolute novelty claim.

## Theorem

Fix α≥−1/2 and 1<p<p1(α). Put d=2α+2, dμ=x^(d−1)dx, a=(d+1)/2, b=(d−1)/2, and define the even/odd entire normalized functions U_i(z)=z^−α J_{α+i}(z), i=0,1, using their power series (no branch ambiguity). Then S_n f converges locally uniformly on the complex plane to the even entire function
\[
G_f(z)=\int_0^\infty K_\alpha(z,y)f(y)\,d\mu(y),\quad
K_\alpha(z,y)=\int_0^1 U_0(zt)U_0(yt)t^{d-1}\,dt.
\]
The outer integral converges absolutely for every complex z, uniformly on compact sets in the standard Hölder bound. This is the canonical pointwise extension of the L² Hankel projection, not a bounded endomorphism of Lp in the original omitted range.

Now assume 1<p≤p0=2d/(d+1), so β=d/p−a≥0 (this range is empty for d=1). Let m=floor β, and for j<β define
\[
A_j(y)=y^j U_{j\bmod2}(y),\qquad M_j(f)=\int_0^\infty f(y)A_j(y)d\mu(y).
\]
These moments are finite, bounded functionals on Lp. Write
\[
E_j(x)=(-1)^j x^{-j-1}U_{1-(j\bmod2)}(x)\quad(x\ge2),
\]
and E_j(x)=0 for 0<x<2.

(a) If β is nonintegral, the precise decomposition is
\[
G_f(x)=\sum_{j=0}^{m} M_j(f)E_j(x)+R_f(x),\qquad
\|R_f\|_{L^p(d\mu)}\le C_{d,p}\|f\|_{L^p(d\mu)}.
\]
Consequently G_f∈Lp iff all M_j(f)=0, j<β. On this closed finite-codimension subspace the limit operator is bounded.

(b) If β=m is a nonnegative integer, define for n≥1
\[
I_n=[2^n,2^{n+1}),\qquad C_n(f)=\int_0^{2^{n-1}} f(y)A_m(y)d\mu(y).
\]
Then the decomposition is
\[
G_f(x)=\sum_{j=0}^{m-1}M_j(f)E_j(x)
 +\sum_{n\ge1}{\bf1}_{I_n}(x)\,C_n(f)E_m(x)+R_f(x),
\qquad
\|R_f\|_p\le C_{d,p}\|f\|_p.
\]
Thus G_f∈Lp iff M_j(f)=0 for every j<m and (C_n(f))_{n≥1}∈ℓp. This includes the original critical p=p0 (m=0), with no full moment existence assumption. It covers every real α allowed by the source, not just integer dimensions. When β is small, (a) says the sole obstruction is the boundary moment H_α f(1) and (b) at p0 gives a cumulative moment ℓp criterion rather than a nonexistent bounded evaluation functional.

## Proof of limit identification

The classical Wronskian integration of the Bessel differential equations gives, for positive real x,y with x≠y,
\[
K_\alpha(x,y)=\frac{x U_1(x)U_0(y)-y U_0(x)U_1(y)}{x^2-y^2}. \tag{K}
\]
Indeed, if u(t)=J_α(xt), v(t)=J_α(yt), then (t(u'v−uv'))'=(y²−x²)tuv, and the boundary term at 0 vanishes from the leading Bessel terms. Substitution of J'_α(z)=αJ_α(z)/z−J_{α+1}(z) and multiplication by (xy)^−α gives (K). The integral definition makes its diagonal removable and extends analytically to all complex z. In normalized notation the formula is also valid for complex z outside z=±y by holomorphic identity.

Fixed-order Bessel small- and large-argument estimates show
\[
|U_i(y)|\le C_\alpha(1+y)^{-b},\quad y\ge0,\ i=0,1. \tag{U}
\]
In particular, for |z|≤R and y≥max(2R,2), (K) gives |K_α(z,y)|≤C_R y^{-a}. For bounded y the integral definition and boundedness of the entire normalized U0 on compact sets give |K|≤C_R. Since ap'>d is equivalent to p<p1, K_α(z,·) has uniformly bounded L^{p'}(dμ) norm on every complex compact set. Holomorphy of G_f follows by dominated integration on compact sets (or Morera), and G_f is even.

The original Lemma 1 with q=p'>p0 gives \|j_n\|_{p'}≤C(1+n)^D for some fixed finite D; use its logarithmic case by enlarging D. Therefore |c_n(f)|≤C(1+n)^D||f||p. The normalized Bessel power series
\[
j_n(z)=\frac{\sqrt{2(\alpha+2n+1)}}{2^{\alpha+2n+1}}
\sum_{l=0}^{\infty}
\frac{(-1)^l z^{2n+2l}}{4^l l!\Gamma(\alpha+2n+l+2)}
\]
is entire, and on |z|≤R the absolute sum is at most
\[
\frac{C_\alpha\sqrt{1+n}\,(R/2)^{2n}}{\Gamma(\alpha+2n+2)}
 e^{R^2/4}
\]
up to a constant depending on α (the rising factorial in the denominator is ≥1 since α+2n+2≥3/2). Thus Σ c_n(f)j_n(z) converges normally, with uniform boundedness of its sums on every compact set, as maps from Lp to C(K).

For bounded compactly supported f the L² expansion converges to the Hankel disk projection by the source's Eq (2) and completeness of Jacobi polynomials. For such f, Fubini through the finite interval 0≤t≤1 computes the same projection as G_f(x) on x>0: Hf bounded on [0,1], its cutoff belongs to L² and L¹(dμ); the inverse integral represents its L² element by the usual Hankel inversion on L¹∩L². Equivalently test against any compactly supported L² function and use unitarity, which gives the same double-integral kernel. The local uniform limit of S_nf on positive x must equal this continuous kernel representative since the L² limit agrees a.e.; the holomorphic identity theorem extends the equality to all complex z. Bounded compactly supported functions are dense in Lp. The uniform compact operator bounds for both sides extend their equality to every f∈Lp. This identifies the original low-p limit completely and proves the stronger normal convergence.

## Proof of moment decomposition

Assume 1<p≤p0 and use β as above. The dimension identity
\[
j-b+d/p'=j-\beta
\]
shows by (U) that A_j∈L^{p'} for j<β, proving the moment statement. All constants below may depend on fixed d,p but not f or n.

Let I_n=[2^n,2^{n+1}) for n≥0, F_n=||f 1_{I_n}||p and F_{−1}=||f 1_{(0,1)}||p; then (Σ_{n≥−1}F_n^p)^{1/p}=||f||p. For x∈I_n, n≥1, divide the y integral into low y<2^{n−1}, near y∈J_n=[2^{n−1},2^{n+2}), and high y≥2^{n+2}. The partition is fixed for each shell, avoiding variable Hilbert-transform cutoffs.

**Low region.** Here y/x≤1/2. Expanding (1−(y/x)^2)^−1 in (K), the first m+1 terms (both parities combined) are exactly Σ_{j=0}^m E_j(x)A_j(y). From (U) and geometric summation the remainder satisfies
\[
\left|K_\alpha(x,y)-\sum_{j=0}^m E_j(x)A_j(y)\right|
 \le C x^{-a-m-1}y^{m+1}(1+y)^{-b}. \tag{L}
\]
Indeed even powers come from xU1(x)U0(y)/x² and odd powers from −yU0(x)U1(y)/x², and all later terms with parity are bounded by the geometric series starting at j=m+1. For a low shell I_l with 0≤l≤n−2, Hölder gives
\[
\int_{I_l}|f|y^{m+1}(1+y)^{-b}d\mu
 \le C 2^{l(m+1-b+d/p')}F_l
 =C 2^{l(m+1-\beta)} F_l.
\]
The integral for y<1 is bounded by C F_{−1}. Taking output Lp norm on I_n gives the bound
\[
C\sum_{l=-1}^{n-2}2^{-(n-l)(m+1-\beta)}F_l,
\]
with a harmless adjustment in constant for l=−1. Since m+1−β>0, the resulting sequence has ℓp norm ≤C||f||p by the elementary discrete Young inequality.

**Restoring full lower moments.** For each j<β replace the low-region coefficient ∫_0^{2^{n−1}}f A_j dμ by the full M_j(f). From (U), for l≥n−1,
\[
\left|\int_{I_l} f A_jd\mu\right|\le C2^{l(j-\beta)}F_l,
\qquad \|E_j1_{I_n}\|_p\le C2^{n(\beta-j)}.
\]
Thus each replacement error on I_n has norm at most
\[
C\sum_{l\ge n-1}2^{-(l-n)(\beta-j)}F_l.
\]
Its ℓp norm is bounded by C||f||p since β−j>0. If β is integral, keep the last coefficient j=m unchanged. It is exactly C_n(f) by the fixed shell partition. No assertion that this critical moment converges or is a bounded global functional is needed.

**High region.** Here y≥2x, so (K) and (U) give
\[
|K_\alpha(x,y)|\le Cx^{-b}y^{-a}.
\]
The Lp output norm on I_n is at most
\[
C\sum_{l\ge n+2}2^{-(l-n)(\beta+1)}F_l,
\]
since d/p−b=β+1 and d/p'−a=−β−1. This is again a summable convolution bound.

**Near region.** For x∈I_n and y∈J_n, both comparable to 2^n, the exact identity
\[
K_\alpha(x,y)=
 \frac{U_1(x)U_0(y)-U_0(x)U_1(y)}{2(x-y)}
+\frac{U_1(x)U_0(y)+U_0(x)U_1(y)}{2(x+y)}
\]
follows from (K). The nonsingular term has the same local norm estimate as a bounded averaging kernel. The singular terms are standard Hilbert transforms in the unweighted line variable of
\(\varphi_i(y)=f(y)y^{d-1}U_i(y)1_{J_n}(y)\), followed by multiplication by U_{1−i}(x) on I_n. The cancellation at the common diagonal makes their sum equal to the original ordinary integral, for a.e. x where the Hilbert principal values exist (the removed diagonal interval contributes vanishing integral since the combined K is continuous there and f is locally L¹). By (U),
\[
\|\varphi_i\|_{L^p(dy)}
 \le C2^{n(b-(d-1)/p)}\|f1_{J_n}\|_{L^p(d\mu)}.
\]
Multiplication by U_{1−i}(x) and conversion of output norm to dμ cost at most C 2^{n((d-1)/p-b)}, exactly inverse. The classical unweighted Hilbert transform Lp bound (1<p<∞) thus gives near contribution norm on I_n ≤C||f1_{J_n}||p. For the nonsingular term, the denominator x+y≥c2^n gives an unweighted integral kernel bound C2^-n on comparable fixed intervals, hence the identical scaling. Each y shell lies in at most three J_n, so p-th norms sum to C||f||p.

**Compact output.** For 0<x<2, the already proved uniform L^{p'} kernel bound gives ||G_f1_(0,2)||p≤C||f||p, and every E_j and shell term was set to zero there. Adding low remainders, restored-moment tails, high, near, and compact proves the claimed decomposition and remainder bound.

## Exact necessity and sufficiency of all stated obstructions

Fixed-order Bessel asymptotic
\[
J_\nu(x)=\sqrt{2/(\pi x)}\{\cos(x-\pi\nu/2-\pi/4)+O(x^{-1})\}
\]
implies, for each fixed j and large n,
\[
c\,2^{n(\beta-j)}\le \|E_j1_{I_n}\|_p\le C\,2^{n(\beta-j)} .
\]
For the lower bound select the portion of I_n where the cosine has modulus ≥1/2, a fixed positive proportion of the interval for all sufficiently large n, and use uniform comparability of powers of x on the shell. At critical j=m=β this norm is bounded above and below by positive constants, independently of n.

If β nonintegral, let j0 be the smallest index with nonzero M_j. The Lp norm of the sum of all finite obstruction terms on I_n is bounded below by
\[
|M_{j0}|\|E_{j0}1_{I_n}\|_p-\sum_{j>j0}|M_j|\|E_j1_{I_n}\|_p,
\]
which grows as at least a positive multiple of 2^{n(\beta-j0)}. Thus the finite obstruction sum is not in Lp. If all moments vanish, the decomposition gives Lp sufficiency.

At critical β=m, Hölder on the low shells gives
\[
|C_n(f)|\le C(F_{-1}+\sum_{l=0}^{n-2}F_l)
\le C(n+1)^{1/p'}\|f\|_p .
\]
(The exponent for each critical shell is m−β=0.) Therefore any nonzero earlier term j0<m dominates the polynomial critical shell norm and all later earlier terms, again making the obstruction sum non-Lp. If all earlier moments vanish, disjoint supports I_n and the critical upper/lower norm bounds establish equivalence of the remaining obstruction's membership in Lp with (C_n)∈ℓp. Adding/subtracting the bounded remainder proves the necessity and sufficiency in both cases.

Optional interpretation: for each integer j<β the Hankel transform of f has a classical derivative of order j near frequency 1, via the absolute bounds y^j (1+y)^−b from (U). The identities U0'=−U1 and U1'=U0−(2α+1)U1/x recursively give ∂_ξ^j U0(ξy) as ± y^j U_{j mod2}(ξy) plus terms with smaller powers r<j, parity U_{r mod2}, and coefficients smooth near ξ=1. Hence simultaneous vanishing of the global M_j is equivalent to vanishing of the permissible frequency-boundary derivatives of H_α f. The critical cumulative condition is genuinely different, since the critical evaluation need not exist.

## Scope

All inputs and all real α in the posed low-p range are covered, including every integer critical β. This answers identification of the original pointwise limit and determines exactly when the limit belongs to its original Lp; it does not assert mean convergence of partial sums or bounded Lp multiplier outside the classical interval. In fact individual j_n generally do not belong to Lp there. The kernel is classical, the new proof identifies its pointwise extension on all these inputs and the complete finite/dyadic obstruction. Earlier mean and weak convergence results and the 2012 PW expansion are credited. No firstness, formal Lean review, or numerical reliance claimed.

**AI Usage.** OpenAI Dot developed the low-frequency moment expansion, fixed-shell kernel estimates and normal-convergence argument, checked sources, and drafted the note.

**AI Reviewers.** A separate OpenAI Dot review independently checked the original question and full proof, including the local kernel cancellation, dyadic exponents and critical necessity. This is not a Lean formalization.
