# All-order differentiable supercritical susceptibility asymptotics (Janson–Warnke 2016)

A complete resolution of the formal-differentiation question. The separate global unimodality problem is not claimed.

## 1. Exact source and scope

Svante Janson and Lutz Warnke, *On the critical probability in percolation*, arXiv:1611.08549v1, 25 November 2016; Electronic Journal of Probability 23 (2018), paper 1, 1–25, DOI 10.1214/17-EJP52. Direct original PDF https://arxiv.org/pdf/1611.08549v1#page=16, printed p16. Author manuscript https://www2.math.uu.se/~svantejs/papers/sj314.pdf#page=16 repeats the exact question. Direct primary retrieved and parsed. Appendix A explicitly proves Theorem A.1, with positive-side Eq(A.2) f_k(λ)=(2λ)^k(1+o(1)), and following discussion: “we conjecture that here too we can take derivatives formally in (A.2)”. They note that leading terms in derivative identity (3.5) cancel, and suggest using Janson–Louchard 2007 (their [20]) Brownian excursion density asymptotics, without carrying it out. Correction to preattack event paraphrase: Eq(A.2) originally has only 1+o(1), NOT 1+O(λ^-3). The stronger differentiable error below is a new consequence, not the source's proved bound.

We solve this entire explicit derivative-asymptotics question for every fixed integer k≥2 and arbitrary derivative order, with all-order expansions. The proof in fact works for real k≥2 (integral defined for k>3/2), but the original moment sequence uses integer k; the real extension is a companion. The source's separate question about unique maximizer/unimodality of the logarithmic derivative on all ℝ (p3) is NOT solved. The finite critical window limit n→∞ at fixed λ is already the source's Theorem1.3 and Appendix C, not a new joint n,λ result.

Let B be the area under a normalized Brownian excursion on [0,1], Ψ(t)=E e^{tB}. Their (3.1)–(3.4), p10, give
\[
 f_k(\lambda)=\frac1{\sqrt{2\pi}}\int_0^\infty x^{k-5/2}\Psi(x^{3/2})
 \exp\{-x^3/6+\lambda x^2/2-\lambda^2 x/2\}\,dx .
\]
This is the k-th moment (k≥2) of the intensity of the limiting critical-window point process of normalized connected component sizes. In particular f_2 is the limiting normalized susceptibility.

## 2. Result

For every fixed integer k≥2 there are coefficients A_{k,r} (r=0,1,...) with A_{k,0}=2^k such that for every M≥1 and j≥0
\[
 f_k^{(j)}(\lambda)=\sum_{r=0}^{M-1} A_{k,r} (k-3r)_{\underline j}\lambda^{k-3r-j}
       + O_{k,M,j}(\lambda^{k-3M-j}),\qquad \lambda\to+\infty .
\]
Here (a)_{\underline j}=a(a−1)...(a−j+1), with empty product 1, so if j>k the leading polynomial simply differentiates to zero. This proves all formal derivatives of Eq(A.2), with error even O(λ^{k−j−3}). In particular j≤k implies the stated positive-side leading derivative with relative O(λ^-3); for j>k the additive bound is the appropriate assertion, not a multiplicative asymptotic to zero.

More explicitly for real k≥2 the full expansion has two series
\[
 f_k(\lambda)\sim \sum_{q\ge0} c_{k,q}(2\lambda)^{k-3q}
          +\lambda^{3-2k}\sum_{r\ge0} d_{k,r}\lambda^{-3r}.
\]
Both series are termwise differentiable to every order, interpreting equal powers by adding their coefficients. Each truncation with q,r<M has O(λ^{k−3M})+O(λ^{3−2k−3M}) before differentiation. For integer k the boundary series starts at q=k−1 on the peak-series grid. The first coefficients are
\[
 c_{k,0}=1,\quad c_{k,1}=2k(k-3),\quad
 d_{k,0}=\frac{2^{k-2}\Gamma(k-3/2)}{\sqrt\pi}.
\]
For integer k the last equals (2k−5)!!; in particular
\[
 f_2(\lambda)=4\lambda^2-\lambda^{-1}+O(\lambda^{-4}),\quad
 f_2'(\lambda)=8\lambda+\lambda^{-2}+O(\lambda^{-5}),\quad
 f_2''(\lambda)=8-2\lambda^{-3}+O(\lambda^{-6}).
\]
Also f_2'''(λ)=6λ^-4+O(λ^-7).
\[
 (\log f_2)'=2/\lambda+3/(4\lambda^4)+O(\lambda^{-7}),\qquad
 (\log f_2)''=-2/\lambda^2-3/\lambda^5+O(\lambda^{-8}).
\]
Thus the logarithmic derivative is strictly decreasing for all sufficiently large positive λ, not global unimodality.

## 3. Brownian area tail input and full moment-generating expansion

Prior precisely: Janson and Louchard, *Tail estimates for the Brownian excursion area and other Brownian areas*, arXiv:0707.0991v1, Theorem1.1, pp1–2, https://arxiv.org/pdf/0707.0991v1#page=2; EJP 12 (2007), no.58, 1600–1632, DOI10.1214/EJP.v12-471. Direct PDF read, exact all-order expansion. If g is the density of B, then for every M≥1
\[
 g(y)=\frac{72\sqrt6}{\sqrt\pi} y^2e^{-6y^2}
       \left(\sum_{r=0}^{M-1} b_r y^{-2r}+O_M(y^{-2M})\right)
 \quad(y\to+\infty),
\]
with b_0=1, b_1=−1/9. They establish the full arbitrary-order density expansion; do not claim new excursion-tail results here.

We need the consequence
\[
 \Psi(t)=\frac{t^2}{2}e^{t^2/24}
       \left(\sum_{r=0}^{M-1} a_r t^{-2r}+O_M(t^{-2M})\right)
 \quad(t\to+\infty),\quad a_0=1,\ a_1=-4.                 \tag{1}
\]
Indeed ty−6y²=t²/24−6(y−t/12)². Put m=t/12, z=y−m. For y≤1 the moment contribution after factoring e^{t²/24} is O(e^{t−t²/24}) since g integrates to ≤1. For y≥1, the tail theorem and continuity on bounded intervals bound g(y) by C y² e^{-6y²} (enlarge C to cover y∈[1,Y_0]). Outside |z|≤m/2, gaussian tails times polynomial contribute O(t^D e^{-c t²}) after factoring out e^{t²/24}. On the central window y=m+z≥m/2, each remainder in the expansion yields at most C_M m^{2-2M} times integrable Gaussian, uniformly. Each term y^{2-2r}=m^{2-2r}(1+z/m)^{2-2r} can be Taylor-expanded to degree 2(M−r)−1 for r<M, with remainder O(|z/m|^{2(M−r)}) uniformly |z/m|≤1/2. Odd terms integrate to zero over the symmetric interval, and extending the even Gaussian moments to ℝ alters by O(t^D e^{-c t²}). This yields an expansion in t^-2 with the stated remainder. For the first coefficients the central density polynomial is y²−1/9; after Gaussian integration,
\[
 \frac{72\sqrt6}{\sqrt\pi}\int_{\mathbb R}
          ((m+z)^2-1/9)e^{-6z^2}\,dz
 =72(m^2+1/12-1/9)=t^2/2-2.
\]
Thus a_1=−4 as claimed. In particular for every t≥0, with some finite C,
\[
 \Psi(t)\le C(1+t^2)e^{t^2/24}.                           \tag{2}
\]
For bounded t continuity follows from the same Gaussian tail; in fact Ψ is entire by dominated convergence on compact complex disks, and agrees with its ordinary moment Taylor series at zero. No derivative expansion for Ψ is required.

## 4. Two saddle expansion of f_k

The exponent after extracting exp(x³/24) from Ψ is exactly
\[
 -x^3/6+\lambda x^2/2-\lambda^2x/2+x^3/24
       =-\frac{x(x-2\lambda)^2}{8}.                      \tag{3}
\]
This completed-square exponent and leading Ψ(t)~t²e^{t²/24}/2 are already in Janson–Spencer (2007), *A point process describing the component sizes in the critical window of the random graph evolution*, Lemma9.7 (printed manuscript p22), https://math.nyu.edu/~spencer/papers/pointprocess.pdf#page=22, Combin. Probab. Comput. 16, 631–658, DOI10.1017/S0963548306008327. Theorem9.5 establishes TV asymptotic normality for the largest component; leading intensity on x≥λ is proven there. Our contribution is the all-order evaluation of both saddles and the cancellation-safe derivative argument.

Split integral f_k at x=λ. On x≥λ, set y=x/(2λ), w=(y−1)√y. This map increases strictly for y≥1/2 because w'(y)=(3y−1)/(2√y)>0. It has local analytic inverse Y(w) at w=0, Y(0)=1 and Y'(0)=1. Fix c>0 small enough, c<1/(2√2), so Y analytic on a real neighborhood of [−c,c] and remains near 1. The peak window is |w|≤c. The complementary part of x≥λ is exponentially small in λ³, by (2),(3): on [λ,3λ] outside the window the exponent −(2λ)^3w²/8≤−c²λ³; on x≥3λ, x−2λ≥x/3, and exponent≤−x³/72. The polynomial weights x^{k-5/2}(1+x³) cause only a polynomial factor in these tails.

### Peak

For x in the window, x≈λ, so (1) with t=x^{3/2} gives
\[
 \frac{x^{k-5/2}}{\sqrt{2\pi}}\Psi(x^{3/2})
 e^{-x^3/6+\lambda x^2/2-\lambda^2x/2}
 =\frac{x^{k+1/2}}{\sqrt{8\pi}}e^{-x(x-2\lambda)^2/8}
 \left(\sum_{r=0}^{M-1}a_r x^{-3r}+O_{k,M}(x^{-3M})\right).
\]
Set z=(2λ)^{3/2}w=(x−2λ)√x, so x=2λY(z/(2λ)^{3/2}) and dx=(2λ)^{-1/2}Y'(w)dz. Integration on z∈[−c(2λ)^{3/2},c(2λ)^{3/2}] gives a sum over r<M of
\[
 a_r(2\lambda)^{k-3r}\int \frac{e^{-z^2/8}}{\sqrt{8\pi}} G_{k,r}\left(\frac{z}{(2\lambda)^{3/2}}\right)dz,
 \quad G_{k,r}(w)=Y(w)^{k+1/2-3r}Y'(w),
\]
plus O(λ^{k−3M}) since Y,Y' are bounded on this window. For each r Taylor-expand G to degree 2(M−r)−1; the remainder is O(|w|^{2(M−r)}) on [−c,c]. Integrating against the variance-4 Gaussian gives error O(λ^{-3(M−r)}), which after multiplying the prefactor is O(λ^{k−3M}); odd terms vanish exactly. Extend the finite even Gaussian moments to ℝ at exponentially small cost. Therefore the x≥λ integral is
\[
 \sum_{q=0}^{M-1} c_{k,q}(2\lambda)^{k-3q}+O_{k,M}(\lambda^{k-3M}),          \tag{4}
\]
where the complete coefficient formula is
\[
 c_{k,q}=\sum_{r+j=q}a_r\,\frac{G_{k,r}^{(2j)}(0)}{(2j)!}\,4^j(2j-1)!!.
\]
This uses (-1)!!=1 when j=0. In particular c_{k,0}=1. Inverting w=s√(1+s), s=Y−1, gives
Y(w)=1+w−w²/2+5w³/8+O(w⁴), hence Y'=1−w+15w²/8+O(w³). For α=k+1/2, the quadratic coefficient of Y^αY' is α(α−4)/2+15/8=(k−1)(k−2)/2. Since a_1=−4 and Gaussian second moment is 4, c_{k,1}=−4+2(k−1)(k−2)=2k(k−3).

### Boundary at x=0

For x≤λ set u=λ²x/2 and η=λ^-3. The integral becomes
\[
 \frac{2^{k-2}}{\sqrt\pi}\lambda^{3-2k}
 \int_0^{\lambda^3/2} u^{k-5/2}e^{-u}H(\eta,u)\,du,
\quad
 H(\eta,u)=\Psi((2u)^{3/2}\eta)
                  \exp(2u^2\eta-\tfrac43u^3\eta^2).
\]
This is integrable near zero for k>3/2. The portion λ≤u≤λ³/2 is exponentially small after the prefactor, by (2),(3): x≤λ implies x(x−2λ)^2/8≥ λ²x/8=u/4, so
\[
 e^{-u}H(\eta,u)\le C(1+x^3)e^{-u/4}\le C(1+8u^3)e^{-u/4}
\]
for λ≥1. For 0≤u≤λ and 0≤θ≤η, all arguments (2u)^{3/2}θ stay in a compact interval and 2u²θ≤2/λ. Thus derivatives of H in θ through any fixed order M are bounded by C_M(1+u)^{D_M}, because Ψ derivatives there are bounded and the exponential is at most e², with derivatives producing polynomial factors. Taylor-expand H in η at zero through degree M−1 with a uniform remainder bounded by C_M η^M(1+u)^{D_M}. The e^{-u} weight makes its integral O(η^M). The Taylor coefficients
\[
 h_r(u)=[\eta^r]\{\Psi((2u)^{3/2}\eta)\exp(2u^2\eta-\tfrac43u^3\eta^2)\}
\]
are finite polynomials in u^{1/2}; extend their integrals to ∞ at exponentially small cost. The x≤λ integral consequently equals
\[
 \lambda^{3-2k}\sum_{r=0}^{M-1}d_{k,r}\lambda^{-3r}
           +O_{k,M}(\lambda^{3-2k-3M}),\qquad
 d_{k,r}=\frac{2^{k-2}}{\sqrt\pi}
          \int_0^\infty u^{k-5/2}e^{-u}h_r(u)\,du.        \tag{5}
\]
Here h_0=1, giving d_{k,0}=2^{k-2}Γ(k−3/2)/√π. Combine (4),(5) to obtain the asserted all-order expansion. In the integer case k≥2 the boundary powers 3−2k−3r are k−3(k−1+r), hence exactly merge into the peak series. For truncation to any common M, retain the boundary terms with k−1+r<M and absorb the rest into the appropriate remainder. This is valid even M<k−1, when the whole boundary contribution is already of order ≤λ^{k−3M}.

## 5. Formal derivatives justified without differentiating an uncontrolled remainder

The key simplification is to use the exact derivative identity (3.5) of the original source:
\[
 f_k'(\lambda)=\tfrac12 f_{k+2}(\lambda)-\lambda f_{k+1}(\lambda).         \tag{6}
\]
It follows from differentiating under the defining integral. For compact λ ranges, (2) gives an exponential bound at infinity dominating λ derivatives, with every derivative introducing only polynomial factors in x and λ; near zero the base bound is O(x^{k-5/2}) and derivatives add only nonnegative powers of x. Thus (6) holds and all f_k are smooth, including the real k extension. By induction on j, each actual derivative f_k^{(j)} is a finite sum of polynomials in λ times f_{k+b}, b nonnegative integer ≤2j. Therefore each derivative possesses an all-order asymptotic expansion in a union of finitely many decreasing real-power arithmetic sequences from (4) and (5). This set of exponents is bounded above and locally finite, and coincident exponents are summed. This observation alone does not establish that the coefficients are the formal derivative coefficients: cancellation must be justified.

Use a general elementary coefficient-matching lemma. Suppose U and its actual derivative U' both possess all-order real-power expansions with exponents bounded above and locally finite (finite union of downward arithmetic progressions suffices), on the positive ray. Choose a smooth φ≥0 not identically zero, compactly supported inside (1,2). For R→∞,
\[
 \int_1^2 U'(Rt)\phi(t)dt=-R^{-1}\int_1^2 U(Rt)\phi'(t)dt.
\]
An expansion of either function gives expansions of these integrals uniformly on t∈[1,2], with arbitrary-order remainders because t is bounded above and away from zero. Each U' coefficient of R^b is multiplied by \(\int t^b\phi\,dt>0\). A term D R^a of U contributes after integration by parts exactly \(aD R^{a-1}\int t^{a-1}\phi\,dt\) on the right, with boundary terms zero. Uniqueness of such asymptotic coefficient expansions follows by dividing the difference by its largest possibly nonzero power, taking R→∞, and iterating; for any real cutoff there are only finitely many powers above it. Hence the full expansion of U' is exactly the formal derivative of the expansion of U. This includes vanishing coefficients from differentiating constant or polynomial terms, without making a relative-error assertion with zero leading term.

Apply the lemma successively to U=f_k^{(j-1)} and U'=f_k^{(j)}, whose expansions are guaranteed by (6) and (4),(5). It proves all formal derivative expansions and exact cancellations to arbitrary order. In particular for integer k≥2 and every M,j, to obtain an O(λ^{k−3M−j}) error, expand the actual finite combinations deeply enough to include all exponents above this cutoff; coefficient matching shows that only the formal powers k−3r−j survive. Any equal-cutoff power is itself of the stated O size. No differentiation of a raw O remainder was assumed. The first two terms of f_2 follow from c_{2,1}=−4 times (2λ)^-1 plus the boundary d_{2,0}=1 times λ^-1. Differentiate using the proven result to obtain the displayed formulas, and use f_2>0 and the ordinary quotient/product algebra for log derivatives.


## Related Work and scope

The all-order Brownian-area density expansion already appears in Janson–Louchard (2007); the leading moment-generating expansion and completed-square identity in Janson–Spencer (2007); the derivative recurrence in Janson–Warnke (2016). The new argument retains both saddle contributions and identifies all actual derivative coefficients without differentiating a raw error. No joint $n,\lambda$ uniform limit or global unimodality is asserted.


## AI Usage

OpenAI Dot developed the two-region expansion and recurrence-based coefficient matching.

## AI Reviewers

An independent OpenAI Dot reviewer checked the source, mathematical proof and scoped priority. No human or proof-assistant verification is claimed.
