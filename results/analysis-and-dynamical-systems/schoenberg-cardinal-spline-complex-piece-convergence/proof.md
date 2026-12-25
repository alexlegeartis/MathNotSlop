# Complex convergence of cardinal spline polynomial pieces (1967/1968)

## Related Work and primary source

Isaac J. Schoenberg, *On spline interpolation at all integer points of the real axis*, Séminaire Delange–Pisot–Poitou (Théorie des nombres), 9e année 1967/1968, exp. no. 1, pp. 1–18, explicitly dated October 1967, Numdam archive https://www.numdam.org/item/SDPP_1967-1968__9_1_A1_0/ ; full primary PDF https://www.numdam.org/item/SDPP_1967-1968__9_1_A1_0.pdf . Theorem 4/5 definitions pp. 1-11–1-13 (PDF pages 12–14); exact final open problem 1°, Eq. (3.22), printed p. 1-14, PDF page 15, visibly verified. Source asks about extension of Theorem 5's real convergence to complex x: if P_{m,ν} is the polynomial of degree 2m−1 representing S_m on (ν,ν+1), the conjecture is P_{m,ν}→F locally uniformly in the complex plane. Also published as same-title Mathematica (Cluj) 10(33), no. 1, 151–170 (1968), exact Eq. (3.22) p.166, author archive https://ictp.acad.ro/popoviciu/about/Schoenberg%201968%20-%20Mathematica%20-%20On%20spline%20interpolation.pdf#page=9 . Theorem 4's bijection of Δ^k y∈ℓ² and PW_k^π and Theorem 5's real convergence are prior, not our novelty. Open problem 2° Hermite interpolation is separate, not addressed.

Related: Schoenberg 1973 *Notes on spline functions III*, Israel J.Math.16,87–93, establishes real-axis convergence for Fourier–Stieltjes integrals; Richards–Schoenberg 1973 *Notes IV*, pp94–102, necessary conditions for real convergence. Schoenberg 1974 *Cardinal interpolation and spline functions VII. The behavior of cardinal spline interpolants as their degree tends to infinity*, J. Anal. Math. 27,205–229 DOI10.1007/BF02788647 (received November 28 1971), contains the proof of the real-axis Theorem 5 according to Madych 2019; publisher full article/selected-paper version and MRC report 1184 unavailable for complete primary inspection, so exact later complex-piece priority cannot be ruled out absolutely. Riemenschneider 1976 power growth, Schoenberg 1976 almost-periodic data/real-axis conjecture and Madych 2019/2020 *On the convergence of cardinal splines*, PII S1063520318302495, discuss the real-axis conclusions (not complex polynomial extensions); Madych explicitly distinguishes the 1976 Bernstein-class conjecture, already refuted therein. Micchelli–Sharma 1984 *Convergence of complete spline interpolation for holomorphic functions*, DOI10.1007/BF02384422, addresses finite equidistant knots and endpoint Hermite data, distinct. A 1982 Peano-remainder convergence paper and 2006 limit-theorem survey concern real-axis norms; no exact later complex-piece theorem or sharp complex operator constant located by targeted title/equation/semantic search. No unconditional firstness claim.


> locally uniformly in the complex plane.
> — Schoenberg, October 1967, Eq. (3.22), p. 1–14.

## Statement

For k≥0 define PW_k^π as the entire functions F of exponential type at most π with G=F^(k)|_R ∈ L²(R). By Schoenberg's Theorem 4 this is precisely the unique interpolation class of data (y_n) with Δ^k y∈ℓ². For m≥max(k,1), let S_m be the unique spline of degree ≤2m−1 with simple knots at the integers, S_m∈C^{2m−2}(R), S_m^(m)∈L², and S_m(n)=F(n); this is the source's spline class H^m / Theorems 2–3. Let P_{m,ν} be the polynomial restriction to (ν,ν+1), extended to complex z.

The conjecture is true. In fact for each fixed integer ν and nonempty compact K⊂C,
\[
\lim_{m\to\infty}\sqrt m
\sup_{\substack{F\in PW_k^\pi\\ \|F^{(k)}\|_{L^2(\mathbb R)}\le1}}
\sup_{z\in K}|P_{m,\nu}(z)-F(z)|
=\pi^{-k}\sqrt{\log 2-\tfrac12}\ \max_{z\in K}|\sin\pi z|.
\tag{A}
\]
Thus P_{m,ν}→F locally uniformly for every F in the original class. Formula (A) is a limit, not a positive asymptotic equivalence when K consists solely of integer points. Polynomials of degree <k are in the seminorm kernel but are reproduced exactly for m≥k, so the supremum is finite. We allow all complex-valued F as in the original. The theorem covers every k, not just ℓ² data. It does not assert diagonal convergence as ν varies with m or settle the different Bernstein-class conjecture.

## 1. Fourier aliases and identification of the spline

Use the Fourier convention \(\widehat G(t)=\int e^{-itx}G(x)dx\), with Plancherel \(\|\widehat G\|_2^2=2\pi\|G\|_2^2\). The classical Paley–Wiener theorem gives support of \(\widehat G\) in [−π,π] and the entire integral representation for G. For t∈[−π,π]\{0}, let \(\omega_l=t+2\pi l\),
\[
q=q(t)=\frac{|t|}{2\pi-|t|}\le1,\quad
r_l=(|t|/|\omega_l|)^{2m},\quad D_m(t)=\sum_{l\in\mathbb Z}r_l,\quad w_l=r_l/D_m(t).
\]
Here r_0=1, D_m≥1, \(\sum_lw_l=1\). Extend at t=0 by w_0=1 and other w_l=0. Define the real-x exponential eigenspline
\[
E_{m,t}(x)=\sum_{l\in\mathbb Z}w_l(t)e^{i\omega_l x}.
\]
It is C^{2m−2}, via absolutely convergent differentiated series (including that highest continuous derivative). It interpolates e^{itn} on the integers. In distributions,
\[
D_x^{2m}E_{m,t}=(-1)^m\frac{t^{2m}}{D_m(t)}
\sum_l e^{i(t+2\pi l)x}.
\]
The last Fourier comb is \(e^{itx}\sum_n\delta_n\) as periodic distribution, so this derivative is supported on the integers. Thus E_{m,t} is a polynomial of degree at most 2m−1 on each open unit cell. Denote the cell extension P_{m,ν,t}(z). For fixed t the joint definition at t=0 is E=1.

We record elementary uniform estimates. For l≠0 and a≥2,
\[
\sum_{l\ne0}(|t|/|\omega_l|)^a\le C q(t)^a
\]
with absolute C: ratios \((2\pi-|t|)/|t+2\pi l|\le1\) and their squares have a uniformly bounded sum since \(|t+2\pi l|\ge\pi(2|l|-1)\), \(2\pi-|t|\le2\pi\). For any integer 0≤j≤2m−2, subtraction of the l=0 term and use of \(|1-w_0|\le\sum_{l\ne0}r_l\) therefore give
\[
\sup_{x\in\mathbb R}|E_{m,t}^{(j)}(x)-(it)^j e^{itx}|
  \le C |t|^j q(t)^{2m-j},\tag{B}
\]
\[
\sup_{x\in\mathbb R}|E_{m,t}^{(j)}(x)|
  \le C |t|^j.\tag{C}
\]
Constants in (B),(C) do not depend on m,j,t. In particular at the origin in frequency the right side (B) is O(|t|^{2m}) for each fixed m,j.

For arbitrary F∈PW_k^π, and sufficiently large m (take m≥k+2), define on R
\[
S(x)=F(x)+\frac1{2\pi}\int_{-π}^{π}\frac{\widehat G(t)}{(it)^k}\big(E_{m,t}(x)-e^{itx}\big)\,dt. \tag{D}
\]
For k=0 the denominator is 1. The value at t=0 is immaterial. The integral and all derivatives through order 2m−2 converge absolutely uniformly for real x by (B), since \(\widehat G\in L^1[-π,π]\) and the near-zero singularity is eliminated. This also proves S∈C^{2m−2} and S(n)=F(n). For j≥k, the Fourier representation of F^{(j)} shows
\[
S^{(j)}(x)=(2\pi)^{-1}
\int_{-π}^{π}\widehat G(t)(it)^{-k}\sum_l w_l(t)(i\omega_l)^j e^{i\omega_l x}\,dt,
\quad k\le j\le2m-2. \tag{E}
\]
Setting j=m, its Fourier transform on the l-th frequency band is the integrand multiplier \(\widehat G(t)(it)^{-k}w_l(i\omega_l)^m\). By D_m≥1,
\[
 |t|^{-k}w_l|\omega_l|^m
 \le |t|^{m-k} (|t|/|\omega_l|)^m.
\]
The squared sum of the ratios over all l is ≤1+C, uniformly; hence S^{(m)}∈L² by Plancherel. The same representation in tempered distributions differentiates to order 2m:
\[
S^{(2m)}=(-1)^m(2\pi)^{-1}\int_{-π}^{π}
           \widehat G(t)(it)^{-k}\frac{t^{2m}}{D_m(t)}
           e^{itx}\,dt\ \sum_n\delta_n .
\tag{F}
\]
One can justify (F) directly by testing Schwartz functions: after differentiation the multiplier independent of l is integrable, since 2m≥k, and the sum of Schwartz test Fourier values over the bands is uniformly absolutely convergent. Equivalently first differentiate (E) from j=m. The smooth coefficient multiplying the Dirac comb is bounded; its exact point values are the Fourier integral at n. This implies S is polynomial of degree ≤2m−1 in each open cell (distribution derivative zero there). The original source's uniqueness identifies S=S_m. This argument does not assume the conjectured complex extension.

## 2. Uniform complex kernel bounds

Fix ν and set a=ν+1/2. For z in a given compact complex set K let R=max_{z∈K}|z−a|. By translation invariance the same estimates below apply for every real cell center a.

For the top derivative j=2m−1, which did not have an absolutely convergent alias sum, use the fact that E_{m,t}^{(2m−2)} is linear on the cell. Evaluate it at ν+1/4 and ν+3/4; difference divided by 1/2 bounds the absolute value of the top derivative by 4 sup|E_{m,t}^{(2m−2)}|. Hence
\[
 |P_{m,\nu,t}^{(2m-1)}(a)|\le C |t|^{2m-2}. \tag{G}
\]
This handles every t, including near zero, without using conditionally convergent series.

The Taylor polynomial of P at a has degrees 0,...,2m−1. Define the error kernel on [−π,π]
\[
H_{m,\nu,k}(t,z)=(it)^{-k}(P_{m,\nu,t}(z)-e^{itz}).
\]
For j≤m and m≥k+2, (B) bounds the j-th Taylor-coefficient difference (before division by j!) by \(C|t|^{j-k}q^{2m-j}\). For j≥k this is at most \(C\pi^{j-k}q^m\): j≤m. For j<k, absorb the factor \(|t|^{j-k}q^{k-j}=(2\pi-|t|)^{j-k}\le\pi^{j-k}\), leaving exponent 2m−k≥m. Thus in both cases the bound is \(C\pi^{j-k}q^m\).

For m<j≤2m−2, (C) bounds the divided difference by \(C\pi^{j-k}\). For the top j=2m−1 use (G) and \(|t|^{2m−2-k}\le\pi^{2m−2-k}\), also ≤C\(\pi^{j-k}\). For j≥2m the only Taylor coefficient is that of e^{itz}, and the same bound holds. In these high-order statements j≥k, so no near-zero singularity. Multiplying each bound by R^j/j! and summing yields
\[
 |H_{m,\nu,k}(t,z)|\le C_{k,R}\big(q(t)^m+\epsilon_m(R)\big),\qquad z\in K,\tag{H}
\]
where \(\epsilon_m(R)=\sum_{j>m}(\pi R)^j/j!\) is superexponentially small as m→∞ for fixed R. This includes R=0 without change.

For real x in the fixed cell, (D) is precisely
\(S_m(x)-F(x)=(2\pi)^{-1}\int\widehat G(t)H(t,x)dt\).
The right side is entire in z: on each compact, (H) is an integrable uniform bound, so Morera's theorem or dominated uniform Taylor series applies. Identity of analytic functions thus gives, for every complex z,
\[
P_{m,\nu}(z)-F(z)=(2\pi)^{-1}\int_{-π}^{π}\widehat G(t)H_{m,\nu,k}(t,z)\,dt.\tag{I}
\]
By Cauchy–Schwarz and Plancherel, the norm of the evaluation error as a functional of F with seminorm \(\|F^{(k)}\|_2\) is exactly \((2\pi)^{-1/2}\|H(\cdot,z)\|_{L^2[-π,π]}\). Equality for a fixed z follows by choosing \(\widehat G\) proportional to \(\overline{H}\) when nonzero, and integrating the entire Paley–Wiener G k times to obtain F (any polynomial integration constants, which are reproduced). Any such primitive retains exponential type at most π, as seen from straight-line integration and polynomial growth factors. Therefore the exact operator norm for compact K is
\[
N_m(K)=\sup_{z\in K}(2\pi)^{-1/2}\|H(\cdot,z)\|_2.\tag{J}
\]
The two suprema commute. All maps are linear.

## 3. Sharp boundary layer

At the positive frequency edge write \(t=t_m(s)=\pi(1-s/m)\), 0≤s≤m. For each fixed s≥0 as m→∞,
\[
r_{-1}=\Big(\frac{1-s/m}{1+s/m}\Big)^{2m}\longrightarrow e^{-4s},\qquad
\sum_{l\notin\{0,-1\}}r_l\longrightarrow0 .
\]
The latter follows by geometric-in-exponent bound since for these l the denominator ratios are bounded strictly below 1 uniformly near t=π, with summable squared ratios. Consequently \(w_{-1}\to(1+e^{4s})^{-1}\), \(w_0\to1-w_{-1}\). For each fixed Taylor derivative j (m eventually large), the same alias decay applies with exponent 2m−j, so
\[
P_{m,\nu,t_m(s)}^{(j)}(a)
 \longrightarrow
 (1-w)(i\pi)^j e^{i\pi a}+w(-i\pi)^j e^{-i\pi a},
\quad w=(1+e^{4s})^{-1}.
\]
The tail of the Taylor polynomial on K is dominated uniformly in m by \(\sum_{j>J}C(\pi R)^j/j!\) using (C),(G), with the finitely many low j uniformly bounded as well. Hence, letting J→∞,
\[
P_{m,\nu,t_m(s)}(z)-e^{it_m(s)z}\longrightarrow
  -2i\sin(\pi z)/(1+e^{4s})
\]
uniformly on K, for every fixed s. The negative edge t=−t_m(s) has the opposite sign (alias l=+1), uniformly on K as well. Division by (it)^k multiplies limiting absolute value by π^{-k}.

For all s≤m, \(\log q(t_m(s))=\log[(1-s/m)/(1+s/m)]\le-2s/m\). Thus (H) bounds H(t_m(s),z) by \(C_{k,R}e^{-2s}\) for all sufficiently large m because \(\epsilon_m(R)\le e^{-2m}\le e^{-2s}\). At t=0 use continuous bound or ignore that single point. Extend the integrand by zero for s>m. Dominated convergence using uniform-in-z pointwise convergence and the integrable majorant proves, uniformly on K,
\[
 \frac m{2\pi}\int_{-π}^{π}|H_{m,\nu,k}(t,z)|^2\,dt\longrightarrow
  4\pi^{-2k}|\sin\pi z|^2
  \int_0^\infty \frac{ds}{(1+e^{4s})^2}.
\]
The factor 4 comes from the squared edge jump 2, while the two edges each contribute the Jacobian π/m. Substituting u=4s and then v=e^{-u}, the integral is
\[
 \tfrac14\int_0^1\frac{v}{(1+v)^2}\,dv=(\log2-1/2)/4.
\]
Square roots and the supremum on K in (J) give (A). The sharp coefficient is achieved asymptotically by data with frequency concentrated in a boundary layer of width 1/m, with the exact evaluation-functional extremizer given by conjugate H. For each fixed F rather than an m-dependent extremizer, Cauchy–Schwarz and absolute continuity of its L² spectral energy also give o(m^{-1/2}) on compact K: choose s≤L at both edges, where Fourier energy tends to zero, then let L→∞ for the (H)-controlled remainder. This is a companion improvement, not another original question.

## Disclosure and limitations

**AI Usage.** OpenAI Dot derived the complex polynomial-piece convergence, the uniform alias estimates and the sharp boundary-layer operator-norm constant; checked sources and drafted the proof.

**AI Reviewers.** A separate OpenAI Dot review independently verified the primary source and proof, including uniform alias bounds and the sharp constant. This is not a Lean formalization. No claim is made for Hermite data, general B_π data, or other spline interpolation schemes. The 1974 full-text limitation remains and no absolute priority claim is made.
