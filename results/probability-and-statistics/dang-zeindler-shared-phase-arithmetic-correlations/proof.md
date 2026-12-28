# The arithmetic Gaussian field of a uniformly marked Ewens permutation (Dang–Zeindler 2013)

A complete resolution of the same-mark joint logarithmic law. Established coupling and partial prior are identified in the proof.

## 1. Exact source, conventions and prior

Kim Dang and Dirk Zeindler, "The Characteristic Polynomial of a Random Permutation Matrix at Different Points", arXiv:1110.4514v2, 28 Aug 2013, https://arxiv.org/pdf/1110.4514v2#page=4 . SPA 124(1) (2014), 411–439, DOI 10.1016/j.spa.2013.08.003. Both v1 (2011) and v2 (2013) downloaded, direct text. The exact question appears in v2 p4, after Proposition 1.2: “A remaining open question is the joint behaviour at different points of log(Z_{n,z}(x)) with z uniform”, and they expect a central limit theorem. Earlier v1 contains related CLTs but did not contain this exact question phrase; use 2013 exact verified date, not unverified 2011 original wording.

Important distinction: Proposition 1.2 uses DIFFERENT independent mark families, sharing the permutation but not the phase marks; the open question asks the SAME marked matrix at several points. Definition 1.1 and Eqs (1.3)–(1.7), https://arxiv.org/pdf/1110.4514v2#page=3 , define log as the sum of principal logarithms over cycles, not the principal logarithm of their whole product. The latter would have bounded imaginary part and is outside the question. Source single-point Prop1.1 assumes x not a root of unity; uniform marks actually avoid zeros for every fixed unit x. No Diophantine hypothesis is needed here, and all rational-ratio points are covered.

For θ>0 fixed, σ_n has Ewens distribution P(σ)=θ^{number of cycles}/(θ)_n (rising factorial). Matrix M_{ij}=z_i δ_{i,σ(j)} with iid Haar unit-circle marks z_i independent of σ. Then Z_{n,z}(x)=det(I−x^{-1}M). Conditional on σ, each cycle of length m has mark T=∏_{i in cycle}z_i, Haar uniform; different cycles are independent. If C_m counts m-cycles, the source log L_n(x):
\[
 L_n(x)=\sum_{m=1}^n\sum_{k=1}^{C_m} h(x^{-m}U_{m,k}),\qquad h(u)=\operatorname{Log}(1-u),
\]
with U_{m,k} iid Haar, independent of all cycle counts. This joint representation uses the SAME U_{m,k} for each x. Principal log is defined a.s. for all finite evaluation sets, since P(U=x^m)=0.

The general vector marked-cycle CLT is already in this source Theorem 3.2 p16 (preceded by univariate Thm3.1 explicitly credited to Hughes–Najnudel–Nikeghbali–Zeindler 2011/2013 Theorem6.2), and Feller coupling Theorem2.2, Lemmas2.3–2.4 p7. These are central prior. The new exact source answer is the correlation matrix including rational-ratio resonances and automatic CLT; the proof below makes the compact Fourier evaluation and moving-point extension explicit rather than claiming a new general CLT.

## 2. Main theorem

Set a_n=√(θ π² log n/12), n≥2. For any fixed finite family x_1,...,x_d∈𝕋, define q_{ij}=order of x_j/x_i as a root of unity, with q_{ij}=∞ when the ratio is not a root of unity. In particular q_{ii}=1. Set 1/∞²=0 and Σ_ij=q_{ij}^{−2}. Then
\[
 a_n^{-1}\big(\Re L_n(x_1),...,\Re L_n(x_d),
               \Im L_n(x_1),...,\Im L_n(x_d)\big)
 \ \Longrightarrow\ N_{2d}(0,\operatorname{diag}(\Sigma,\Sigma)).
\]
The two real Gaussian vectors are independent, and their covariance matrices are exactly Σ. In particular fixed distinct x_i,x_j have independent limits precisely when their ratio is not a root of unity; otherwise both real and imaginary correlations are q^{-2}>0. For pairwise distinct points Σ is strictly positive definite, indeed Σ≽(6/π²)I. Repeated points simply give repeated coordinates. The actual covariance matrices, not only weak limits, converge to these matrices.

For example, x and −x always have limiting correlation 1/4, also if x itself is irrational in angle. Thus sharing uniform marks changes the answer from independent mark families in Prop1.2. This does not refute Prop1.2; its independent-matrix hypothesis is different. No claim for unmodified permutation matrices (their arithmetic and zeros differ).

## 3. Exact cycle Fourier moments

Haar U=e^{it}, t uniform on (−π,π] or [0,2π). For 0<r<1, h_r(U)=Log(1−rU)=−∑_{ℓ≥1}r^ℓ U^ℓ/ℓ (analytic branch equals principal because Re(1−rU)>0). For U≠1, radial convergence gives h(U)=Log(1−U), with Re(1−U)>0. Orthogonality of Haar Fourier modes and ∑1/ℓ²<∞ imply h_r is Cauchy in L² as r↑1 and its limit is h, since pointwise convergence identifies any L² subsequential a.s. limit. Its mean is exactly zero and h(e^{it}) has finite absolute p-th moment for each finite p>0: |Im h|≤π/2, and |Re h|=|log(2|sin(t/2)|)| has only logarithmic singularity, so ∫_0^ε |log t|^p dt<∞. Rotation of U keeps all its marginal moments unchanged.

For cycle length m and points x_i,x_j, define H_i=h(x_i^{−m}U). L² Fourier expansion gives
\[
 \mathbb EH_i=0,\qquad
 \mathbb E H_iH_j=0,\qquad
 \mathbb EH_i\overline{H_j}
 =K_m(x_j/x_i):=\sum_{\ell=1}^{\infty}
       \frac{(x_j/x_i)^{m\ell}}{\ell^2}.
\]
Indeed only equal frequencies survive in the conjugated product, and no positive pair survives without conjugation. L² convergence and Cauchy–Schwarz justify taking expectations of products. For real coordinates R_i=Re H_i, I_i=Im H_i it follows
\[
 \mathbb ER_iR_j=\mathbb EI_iI_j=\tfrac12\Re K_m(x_j/x_i),\quad
 \mathbb ER_iI_j=-\tfrac12\Im K_m(x_j/x_i),\quad
 \mathbb EI_iR_j=\tfrac12\Im K_m(x_j/x_i).
\]
Since K_m(j,i) is conjugate across swapped indices, signs are consistent with symmetric covariance. Crucially, every linear projection of the 2d-dimensional mark vector has mean zero and absolute third moment bounded uniformly over m, over all evaluation points, and over n for moving points; use finite d, triangle inequality in L³ and rotation invariance.

## 4. Feller coupling and Gaussian limit

We use the exact established Ewens Feller coupling, not a new random-permutation CLT. Dang–Zeindler v2 Theorem2.2 p7 couples C_m, m≤n, to independent P_m~Poisson(θ/m), m≥1. Lemmas2.3–2.4 there give
\[
 \mathbb E|C_m-P_m|\le K_\theta/n+(\theta/n)\Psi_n(m),\quad
 \Psi_n(m)\le K'_\theta(1-m/n)^{\theta-1}\ (m<n),\quad
 \Psi_n(n)\le K''_\theta n^{1-\theta}.
\]
Consequently ∑_{m=1}^n E|C_m−P_m|=O_θ(1). For θ≥1 this follows directly from (1−m/n)^{θ−1}≤1; for 0<θ<1, rewriting r=n−m gives n^{−θ}∑_{r=1}^{n−1}r^{θ−1}=O_θ(1) by integral comparison. The term m=n contributes O(n^{−θ}). This is also the bounded-mark specialization of the prior Eq(3.6)–(3.7), p15.

Use one array of iid Haar marks independent of this coupling. Replacing C_m by P_m changes the unnormalized log vector in expected Euclidean norm by at most
\[
 \sum_m \mathbb E|C_m-P_m|\,
 \sup_{m,n}\mathbb E\|(\Re H,\Im H)\|=O_{\theta,d}(1).
\]
Thus the change divided by a_n tends to zero in L¹, even for moving points. The resulting Poisson-marked sum has independent blocks indexed by m.

For any fixed real test vector t∈ℝ^{2d}, let X_m be projection of one mark vector along t. The log characteristic function of its normalized Poisson-marked sum is exactly
\[
 \sum_{m=1}^n \frac{\theta}{m}
 \{\mathbb E e^{i X_m/a_n}-1\}
 =-\frac{\theta}{2a_n^2}\sum_{m=1}^n\frac{\mathbb E X_m^2}{m}
    +O_{\theta,d,t}((\log n)^{-1/2}).
\]
The linear term vanishes, and the error follows from |e^{is}−1−is+s²/2|≤|s|³/6 and uniform absolute third moments. Thus every covariance limit implies a centered Gaussian limit, whether nonsingular or singular, by Lévy's theorem and Cramér–Wold; the L¹ coupling returns the result to the original counts.

For actual unnormalized covariance matrices, conditional on all counts the marks are independent with conditional mean zero, so the covariance is ∑ E C_m Cov(one m-mark). Uniform bounded second moments and ∑|E C_m−θ/m|≤∑E|C_m−P_m|=O(1) show the same limit for all actual normalized covariance entries. No uniform integrability of an unknown weak limit is assumed.

## 5. Arithmetic covariance, fixed points

Put
\[
 F_n(z)=\frac{1}{\log n}\sum_{m=1}^n \frac{z^m}{m},\quad |z|=1.
\]
If z=1 then F_n(z)→1 by harmonic sum. If z≠1, bounded geometric partial sums and summation by parts show ∑_{m≤n}z^m/m uniformly bounded for that fixed z, so F_n(z)→0. Uniformly in z,n≥2, |F_n(z)|≤H_n/log n≤1+1/log 2.

For a fixed ratio w=x_j/x_i,
\[
 \frac1{\log n}\sum_{m≤n}\frac{K_m(w)}{m}
 =\sum_{\ell≥1}\frac{F_n(w^\ell)}{\ell^2}
 \ \longrightarrow\ 
 \sum_{\ell:\ w^\ell=1}\frac1{\ell^2}
 =\frac{\pi^2}{6q_{ij}^2}.
\]
Absolute summability and the uniform bound justify the exchange and dominated convergence. The limit is real. Combining with the cycle real/imag formulas and a_n²=θπ² log n/12 gives exactly diag(Σ,Σ), including zero cross real-imag covariances. For pairwise distinct points, each frequency ℓ contributes the PSD matrix with entries 1_{(x_j/x_i)^ℓ=1}; it is a block-diagonal-by-equivalence all-ones matrix. The ℓ=1 contribution is I, therefore Σ≽(1/ζ(2))I=6/π² I. This establishes that nonzero correlations at distinct points are not degeneracy artifacts.

## 6. Moving-point companion and sharp crossover

The same proof extends to any finite family x_{i,n}∈𝕋, if suitable pairwise angular approach rates exist. This is a companion, not claimed as another original Dang–Zeindler question. For z=e^{iv}, write δ=dist(v,2πℤ)∈[0,π]. Uniformly over z on the unit circle, n≥2,
\[
 \sum_{m=1}^n \frac{z^m}{m}
 = \log\big(\min\{n,\max(1,\delta^{-1})\}\big)+O(1),
\]
where δ=0 means δ^{-1}=∞, and the complex remainder is uniformly bounded. Proof: if δ≤1/n, replace e^{imv} by 1, total error ≤nδ≤1, and H_n=log n+O(1). If 1/n<δ<1, take M=⌊1/δ⌋ (1≤M<n). The first M terms differ from H_M by at most Mδ≤1. Partial sums of the remaining geometric series have magnitude at most 2/|1−e^{iv}|≤C/δ, and summation by parts bounds the tail by C/(Mδ)=O(1), since Mδ≥1/2. Then H_M=log(1/δ)+O(1). If δ≥1, the whole weighted geometric sum is O(1), and the displayed logarithm is zero.

In particular suppose w_{ij,n}=x_{j,n}/x_{i,n}→w_{ij}. If w_{ij} has infinite order, for each fixed ℓ, w_{ij,n}^ℓ stays away from 1, and normalized harmonic correlation tends to zero. If w_{ij} has finite order q, choose the small angular deviation v_n of w_{ij,n}/w_{ij}; assume β_{ij}=lim log(1/|v_n|)/log n exists in [0,∞] (with zero deviation convention +∞), or only that its clipping to [0,1] converges. For each fixed ℓ divisible by q, δ_n=ℓ|v_n| for large n, so F_n(w_{ij,n}^ℓ)→min(1,β_{ij}); for ℓ not divisible by q the limit is zero. Dominated convergence using H_n/log n then gives the normalized covariance
\[
 \Sigma^{\mathrm{moving}}_{ij}=
 \begin{cases}
 0,&q_{ij}=\infty,\\
 \min(1,\beta_{ij})/q_{ij}^2,& q_{ij}<\infty .
 \end{cases}
\]
Diagonal entries are 1 (zero deviation exactly), imaginary cross block is zero uniformly in points at the scale 1/log n, and full joint Gaussian convergence follows from Section4, even if the limit is singular. For example two fixed-angle locations approaching the same point at distance n^{-β} have covariance min(1,β); locations approaching a nontrivial rational ratio of order q at that rate have covariance min(1,β)/q². If the rates oscillate, the same computation gives subsequential Gaussian laws, which need not coincide. No claim about mesoscopic eigenvalue counts normalized by a smaller scale where cancellation of log n terms demands more precise asymptotics.


## Related Work and scope

The established marked-cycle theorem of Hughes–Najnudel–Nikeghbali–Zeindler (2013, Theorem 6.2) and the original Dang–Zeindler Theorem 3.2 provide the general Gaussian mechanism. The cycle factorization is prior Dehaye–Zeindler (2013), §4.2. Wieand (2003) and Bahier (2019), Theorem 2, prove joint arc-count laws; the variance formula already gives the imaginary pair covariance by the cyclewise identity between arc counts and differences of imaginary logarithms. The present Fourier evaluation supplies the full real and cross covariances and the same-mark complex field, including moving ratios. No general new marked-cycle CLT is claimed.


## AI Usage

OpenAI Dot developed the proof.

## AI Reviewers

An independent OpenAI Dot reviewer verified the mathematics, source and scoped priority. No human or proof-assistant verification is claimed.
