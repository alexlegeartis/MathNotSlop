# Spherical rearrangement and Schatten norms: the sharp exponent classification (1976)

Simon (1976), §4 Conjecture 2, printed p. 374: [primary paper](https://math.caltech.edu/SimonPapers/73.pdf#page=8), [DOI](https://doi.org/10.1090/S0002-9947-1976-0423128-X). The two original inequalities compare strong and weak Schatten norms of the kernel operator f(x−y)g(y) with its separately spherical-rearranged factors. The weak convention is on printed p. 370. The strong result at even integers is credited to the source.

## Main theorem
For each dimension \(d\ge1\):
1. The strong inequality in Conjecture 2 holds for all nonnegative \(f,g\) exactly for the even integer exponents \(p=2,4,6,\ldots\) among finite \(p\ge2\). Positivity at those exponents is Simon's own Proposition 4.5. For every other finite \(p>2\), a strictly positive radial \(f\in L^1\cap L^2\) and a radial nonincreasing \(g\) give the strict reverse inequality.
2. The weak inequality fails for every finite \(p\ge2\) in every dimension, even with Gaussian \(f^*\) and radial nonincreasing \(g\), and with \(f>0\). The counterexamples may use \(g=1_{B_L}\), or strictly positive radial nonincreasing \(g\) by arbitrarily small positive-tail perturbation. Thus no ambiguity over whether “positive” means nonnegative or strictly positive.
3. At \(p=\infty\), if considered, the usual operator norm inequality follows from BLL on the bilinear pairing \(\int f(x-y)g(y)|u(y)||v(x)|\,dxdy\), with \(\|u^*\|_2=\|u\|_2\), etc. It is not a new part.
Proof uses elementary real-analyticity of a positive finite measure's characteristic function, annular equimeasurable swaps, and the leading trace limit (proved below, not asserted as a new semiclassical theorem).

## 1. A general annular swap
Use the nonunitary Fourier transform \(\widehat f(\xi)=\int e^{-ix\cdot\xi}f(x)\,dx\), inverse factor \((2\pi)^{-d}\). Write \(c_d=|B_1|\), \(r(u)=(u/c_d)^{1/d}\). Radial integration is simply \(\int_{\mathbb R^d}q(|x|)\,dx=\int_0^\infty q(r(u))\,du\).
Given a continuous strictly radially decreasing positive \(f_0(x)=F(|x|)\) in \(L^1\cap L^2\), choose radii \(0<a<b\), volume coordinates \(u_a=c_da^d,u_b=c_db^d\), and \(\epsilon>0\) smaller than the gap \(u_b-u_a\). Define an involution \(\sigma_\epsilon\) of \([0,\infty)\) exchanging \([u_a,u_a+\epsilon)\) and \([u_b,u_b+\epsilon)\) by translation, identity elsewhere, and set
\[
 f_\epsilon(x)=F(r(\sigma_\epsilon(c_d|x|^d))).
\]
It is radial, strictly positive, bounded when \(f_0\) is, and equimeasurable to \(f_0\), so \(f_\epsilon^*=f_0\). Let \(D_\epsilon=f_\epsilon-f_0\). Its support is the union of two annuli of total volume \(2\epsilon\) and its amplitude bounded independently of \(\epsilon\). For any continuous radial \(Q\),
\[
 \epsilon^{-1}\int Q(x)D_\epsilon(x)\,dx\longrightarrow (F(a)-F(b))(Q(b)-Q(a)).
\]
This follows by integrating the exact product \([F(r(u_a+v))-F(r(u_b+v))][Q(r(u_b+v))-Q(r(u_a+v))]\) over \(0\le v<\epsilon\). Thus any increase of a radial first-variation kernel between a and b yields a profitable equimeasurable perturbation. All modifications have finite support and preserve Lp norms.

## 2. Strong Fourier inequality fails for every non-even p>2
Choose the explicit strictly radially decreasing Schwartz profile
\[
 f_0(x)=(2+|x|^2)e^{-|x|^2/2},\qquad \widehat f_0(\xi)=(2\pi)^{d/2}(d+2-|\xi|^2)e^{-|\xi|^2/2}.
\]
The spatial radial derivative equals \(-r^3 e^{-r^2/2}\), strictly negative for \(r>0\). The Fourier transform follows by differentiating the Gaussian transform. It is real radial with a simple zero along any radial line at \(r_0=\sqrt{d+2}\).
Set \(\phi(\xi)=|\widehat f_0(\xi)|^{p-2}\widehat f_0(\xi)\), and \(\psi(x)=(2\pi)^{-d}\int e^{ix\cdot\xi}\phi(\xi)\,d\xi\). Since \(\phi\in L^1\), \(\psi\) is continuous, real radial, tending to zero at infinity. The function \(t\mapsto \phi(te_1)\) is real analytic near t=0 (positive Gaussian-polynomial factor to real power). At \(t=r_0\), it is a nonzero analytic factor times \(\operatorname{sgn}(r_0-t)|r_0-t|^{p-1}\), which is not real analytic unless p is an even integer.

**Analytic positivity lemma.** If the continuous inverse Fourier transform \(\psi\) above were everywhere nonnegative, Gaussian cutoff and the approximate identity in frequency give
\(\int e^{-\eta|x|^2}\psi(x)\,dx\to\phi(0)\) as \(\eta\downarrow0\). The identity follows by inserting the integral defining \(\psi\), Fubini, and the Gaussian Fourier transform. Monotone convergence then yields \(\psi\in L^1\), total mass \(\phi(0)>0\), and its Fourier transform is \(\phi\). Therefore \(\phi(te_1)/\phi(0)\) is the characteristic function of the first-coordinate projection of the probability density \(\psi/\phi(0)\).
Any characteristic function \(H\) of a real law that is real analytic near 0 is real analytic on all of \(\mathbb R\). Here is a proof to avoid an unstated moment assumption. For any positive integer m, expand \(|e^{ihx}-1|^{2m}/h^{2m}\) as a finite linear combination of \(e^{ikhx}/h^{2m}\), \(|k|\le m\). The coefficients cancel all Taylor powers of order <2m (the expression has a zero of exact order 2m at h=0). Since H is analytic near 0, the expectation has finite limit. Fatou implies \(\mathbb E|X|^{2m}<\infty\), and the usual derivative identity gives \(\mathbb E X^{2m}=(-1)^m H^{(2m)}(0)\). Cauchy estimates on a complex disk about zero defined by the convergent Taylor series yield \(\mathbb E X^{2m}\le C(2m)!R^{-2m}\) for some \(R>0\), all m. Thus \(\mathbb E\cosh(sX)<\infty\) for \(0<s<R\), by the nonnegative series; \(\mathbb E e^{s|X|}\le2\mathbb E\cosh(sX)<\infty\). The characteristic function extends holomorphically to the strip \(|\Im z|<s\) by dominated differentiation on each smaller strip, hence real analytic everywhere. This contradicts the nonanalytic simple zero of \(\phi(te_1)\) for non-even p.
Consequently \(\psi<0\) at some radius. Since \(\psi\to0\), there exist \(0<a<b\) with \(\psi(a)<\psi(b)\) (if the negative point is 0, first move a slightly positive by continuity). Fix such a,b and form the swap of §1. Then
\[
 \int \psi D_\epsilon=c\epsilon+o(\epsilon),\quad c>0.
\]
Let \(J(f)=\int|\widehat f|^p\). The standard scalar Taylor bound (valid for real or complex \(z,w\); here radial real transforms suffice) is
\[
 \left||z+w|^p-|z|^p-p|z|^{p-2}\Re(\bar z w)\right|
 \le C_p (|z|^{p-2}|w|^2+|w|^p).
\]
It follows from the second derivative bound of \(|z|^p\) for p>2 along a segment and \((|z|+|w|)^{p-2}\le C_p(|z|^{p-2}+|w|^{p-2})\).
Hausdorff–Young with \(p'=p/(p-1)\) gives \(\|\widehat{D_\epsilon}\|_p=O(\epsilon^{1/p'})\) because \(D_\epsilon\) is bounded on support of volume \(2\epsilon\). Hölder therefore bounds the integrated Taylor remainder by
\[
 O(\|\widehat f_0\|_p^{p-2}\|\widehat{D_\epsilon}\|_p^2+\|\widehat{D_\epsilon}\|_p^p)
 =O(\epsilon^{2-2/p}+\epsilon^{p-1})=o(\epsilon).
\]
By Fubini, since \(\phi,D_\epsilon\in L^1\), the linear term is \(p(2\pi)^d\int\psi D_\epsilon\). Hence for small positive \(\epsilon\),
\[
 \|\widehat{f_\epsilon}\|_p^p>\|\widehat{f_0}\|_p^p=\|\widehat{f_\epsilon^*}\|_p^p.
\]
No special arithmetic or integer-radius assumption. This proves the claimed all non-even p, all d, strong Fourier result. It does not concern optimizing indicators.

## 3. Weak Fourier inequality fails for every finite p≥2
In fact the scalar weak Fourier counterexample works for every finite p>0. Let \(f_0(x)=(2\pi)^{-d/2}e^{-|x|^2/2}\), so \(\widehat f_0(\xi)=e^{-|\xi|^2/2}\). For \(0<t<1\), the weak functional is \(t^p c_d(2\log(1/t))^{d/2}\), with its unique maximum at \(t_0=e^{-d/(2p)}\), radius \(R=\sqrt{d/p}>0\).
Let \(\Omega_d(s)=\int_{S^{d-1}}\cos(s\omega_1)\,d\sigma(\omega)\) for normalized surface probability (d=1 gives cos). This kernel oscillates; a short proof for d≥2: as the radial Fourier transform of surface measure on the unit sphere it solves \(\Omega''+(d-1)s^{-1}\Omega'+\Omega=0\) with \(\Omega(0)=1,\Omega'(0)=0\), by the Helmholtz identity \(\Delta_\xi \widehat\sigma=-\widehat\sigma\). The transformed \(u=s^{(d-1)/2}\Omega\) satisfies \(u''+[1-(d-1)(d-3)/(4s^2)]u=0\). On sufficiently large s the bracket is ≥1/2. If a nonzero solution stayed positive forever there, its derivative would decrease; should derivative ever become negative the function would cross zero in finite time, and if not then \(u''\le-u(s_0)/2\) forces the derivative negative. The same holds for a solution staying negative. Zeros are simple by ODE uniqueness, so infinitely many sign changes. Thus choose \(0<a<b\) with \(\Omega_d(Ra)<\Omega_d(Rb)\). The Gaussian \(F(a)>F(b)\).
Under the annular swap in §1, radial Fourier integration applies directly with \(Q(x)=\Omega_d(s|x|)\), and
\[
 \epsilon^{-1}\widehat{D_\epsilon}(se_1)\longrightarrow
 (F(a)-F(b))[\Omega_d(sb)-\Omega_d(sa)]
\]
uniformly on any compact s interval by uniform continuity of the integrand in the exact annular formula. This limit is strictly positive at \(s=R\), hence positive bounded away from zero in a fixed small radius neighborhood of R. For small \(\epsilon>0\), \(\widehat{D_\epsilon}>0\) on this whole neighborhood. Away from the boundary but inside the ball \(s\le R-\delta\), the original Gaussian transform is larger than \(t_0\) by a positive margin, and \(\sup|\widehat{D_\epsilon}|\le\|D_\epsilon\|_1=O(\epsilon)\). Therefore \(\widehat{f_\epsilon}(se_1)>t_0\) for every \(0\le s\le R\), including the boundary; continuity also gives some strictly larger ball contained in this superlevel set. It follows that
\[
 \|\widehat{f_\epsilon}\|_{L^{p,\infty}}^p
 \ge t_0^p|\{|\widehat{f_\epsilon}|>t_0\}|
 >t_0^p c_d R^d =\|\widehat{f_0}\|_{L^{p,\infty}}^p.
\]
Here weak quasi-norm defined as \(\sup_{t>0}t|\{|u|>t\}|^{1/p}\). This is a fixed-Gaussian rearrangement counterexample, including every even exponent and p=2, and does not invoke any relation to strong norm.

## 4. Strong and weak Fourier-to-Schatten transfer, including p=2
Let real nonnegative \(f\in L^1\cap L^2(\mathbb R^d)\), let \(B_L\) be the ball of radius L and \(g_L=1_{B_L}\). Define \(A_L=A_{f,g_L}=C_f M_{g_L}\). It is Hilbert–Schmidt with \(\|A_L\|_2^2=|B_L|\|f\|_2^2\) and \(\|A_L\|_{\rm op}\le\|f\|_1\) by Young. Let \(\tilde f(x)=f(-x)\), \(h=\tilde f*f\), a bounded continuous nonnegative even function in \(L^1\) with \(\widehat h=|\widehat f|^2\). The positive trace-class \(K_L=A_L^*A_L\) is the compression of convolution by h to \(B_L\) with kernel \(1_{B_L}(x)h(x-y)1_{B_L}(y)\). Its positive eigenvalues \(\lambda_{L,j}=s_j(A_L)^2\) lie in \([0,M]\) with \(M=\|f\|_1^2\).

For every integer k≥1,
\[
 |B_L|^{-1}\operatorname{Tr} K_L^k\longrightarrow
 h^{*k}(0)=(2\pi)^{-d}\int|\widehat f|^{2k}d\xi.
\]
For k=1 this is exact by the Hilbert–Schmidt calculation and Plancherel. For k≥2 the cyclic kernel integral \(\int_{B_L^k}\prod_{i=1}^k h(x_i-x_{i+1})\,dx_i\), \(x_{k+1}=x_1\), is valid from Hilbert–Schmidt kernel composition and trace of a product of two HS operators. Substitute \(x_j=x_1+y_j\), \(y_1=0\), and integrate \(x_1\). The remaining kernel is multiplied by \(|B_L\cap(B_L-y_2)\cap\cdots\cap(B_L-y_k)|/|B_L|\), tending to 1 for every fixed y and bounded by 1. The cyclic product is integrable over all \(y_2,\ldots,y_k\), with bound \(\|h\|_\infty\|h\|_1^{k-1}\) by repeated integration of a linear chain. Dominated convergence gives the convolution at zero; Fourier inversion valid since \(|\widehat f|^{2k}\in L^1\) by Plancherel and boundedness.

Define finite positive measures
\[
 \nu_L=|B_L|^{-1}\sum_j \lambda_{L,j}\,\delta_{\lambda_{L,j}},
 \quad
 \int G\,d\nu=(2\pi)^{-d}\int |\widehat f(\xi)|^2G(|\widehat f(\xi)|^2)\,d\xi.
\]
The moment limits show \(\nu_L\Rightarrow\nu\) on compact \([0,M]\), by uniform polynomial approximation; total masses converge (in fact coincide). Importantly \(\nu(\{0\})=0\) because of its \(|\widehat f|^2\) weight, even if \(\widehat f=0\) on positive measure. Hence for finite p≥2 the continuous function \(\lambda^{p/2-1}\) (constant 1 for p=2) gives
\[
 |B_L|^{-1}\|A_L\|_p^p\longrightarrow (2\pi)^{-d}\|\widehat f\|_p^p.
\]
For the weak norm put \(q=p/2\ge1\), \(H_L(t)=\int_{(t,M]}\lambda^{-1}d\nu_L=\#\{j:\lambda_{L,j}>t\}/|B_L|\), and similarly \(H(t)=(2\pi)^{-d}|\{\xi:|\widehat f(\xi)|^2>t\}|\). At every t>0 with \(\nu(\{t\})=0\), \(H_L(t)\to H(t)\) by weak convergence and boundedness/continuity away from the single jump. We claim
\[
 \sup_{t>0} t^qH_L(t)\longrightarrow\sup_{t>0}t^qH(t).
\]
To justify uniform treatment of near-zero thresholds, for \(0<t\le r\le M\) split at r:
\[
 t^qH_L(t)\le M^{q-1}\left[\nu_L((0,r])+(t/r)\nu_L((r,M])\right].
\]
Since \(\nu(\{0\})=0\), first choose a small continuity r with \(\nu([0,r])\) small, then restrict \(t\le\delta\ll r\); the right side is uniformly small for large L. This works even at q=1 without a spurious uniform HS-tail assumption. For the upper bound at thresholds bounded away from zero, take a near-maximizing sequence \(t_L\to t>0\) along a subsequence and compare \(H_L(t_L)\le H_L(s)\) for continuity points \(s<t\). Hence \(\limsup t_L^qH_L(t_L)\le t^qH(t-)\), which is at most \(\sup_{s>0}s^qH(s)\) by \(s\uparrow t\). Thresholds >M give zero. For the converse, continuity points are dense and by approaching any threshold from below one obtains values at least its strict-tail value in the limit; the convergence at those points proves the liminf. This proves the claim. By the definition of weak Schatten norm, \(\sup_{t>0}t^qH_L(t)=|B_L|^{-1}\|A_L\|_{p,w}^p\) (using strict inequality at levels does not change the supremum). Thus
\[
 |B_L|^{-1}\|A_L\|_{p,w}^p\longrightarrow (2\pi)^{-d}\|\widehat f\|_{L^{p,\infty}}^p\quad(2\le p<\infty).
\]
This is a full norm convergence of the normalized scalars, not merely convergence of fixed-threshold counting functions.

Apply to each \(f=f_\epsilon\) and \(f_0=f_\epsilon^*\) from §2 or §3; since \(g_L^*=g_L\), the respective strict limiting gaps imply strict reverse inequalities for all sufficiently large finite L. Both examples are in \(L^1\cap L^2\) and positive, so operators belong to all indicated Schatten classes.
If g is required to be strictly positive everywhere, at the selected finite L replace \(g_L\) by \(g_L+\eta e^{-|x|^2}\), radial nonincreasing, hence fixed under rearrangement. Operator difference has HS norm \(\eta\|f\|_2\|e^{-|\cdot|^2}\|_2\to0\); the same is true for \(f_0\). Strong p≥2 norms are continuous. Weak p≥2 norms are also continuous under HS convergence: singular-count inequality \(N_{A+E}(t)\le N_A((1-\theta)t)+N_E(\theta t)\) for \(0<\theta<1\) follows from the standard singular value sum inequality. Thus \(\|A+E\|_{p,w}^p\le(1-\theta)^{-p}\|A\|_{p,w}^p+\theta^{-p}\|E\|_{p,w}^p\), with \(\|E\|_{p,w}\le\|E\|_2\). Reverse the roles, let \(\|E\|_2\to0\), then \(\theta\downarrow0\). The strict gaps persist. This answers both exact original clauses.


## Related work and review

Simon's 1976 Proposition 4.5 covers the strong even-exponent cases, and the 2005 book repeats the conjectured extension. Suragan (2016), Theorem 2.1 gives a conditional inverse-resolvent criterion; the related [conference article](https://doi.org/10.1063/1.4959628) has inaccessible complete text. The present examples do not concern the distinct Peller pointwise comparison, nor Fourier indicator extremization.

**AI Usage.** OpenAI Dot derived the proofs and checked the exact original questions and related partial results.

**AI Reviewers.** A separate OpenAI Dot review independently verified the source and proofs, including the weak-norm limit at p=2. This is not a Lean formalization.
