# Hardy-space inclusions for Sheil–Small's Hadamard spaces (1977)

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

## Original question

[Hayman–Lingham (2019), Problem 8.1, author edition p. 188](https://arxiv.org/pdf/1809.07200#page=189) asks for relations between Sheil–Small's spaces \(P_L\) and Hardy spaces \(H^p\), \(0<p<1\). The problem dates to the [1977 collection](https://doi.org/10.1112/blms/9.2.129); the 2018 accessible author edition reports no progress. For nonnegative nondecreasing \(L_n\) with \(\sum L_nr^n<\infty\) for all \(0<r<1\), analytic \(f=\sum a_kz^k\) belongs to \(P_L\) if there is \(A<\infty\) with \(\|P*f\|_\infty\le A L_n\|P\|_\infty\) for every degree-\(n\) polynomial. The product is coefficientwise and the norm is the circle supremum. The same bound for polynomials of degree at most \(n\) follows by monotonicity.

## Theorem

For every \(0<p<1\),
\[
H^p\subseteq P_L \quad\Longleftrightarrow\quad
\inf_{n\ge0} L_n/(n+1)^{1/p-1}>0,
\qquad
P_L\subseteq H^p\quad\Longleftrightarrow\quad \sup_n L_n<\infty .
\]
Each inclusion, when applicable, is strict. If neither condition holds the two spaces are incomparable. The optimal degree-\(n\) multiplier norm on the Hardy unit ball grows as \((n+1)^{1/p-1}\), up to constants depending on \(p\).

## Hardy space into \(P_L\)

Write \(\gamma=1/p-1>0\). By subharmonicity and the Poisson estimate,
\[
\max_t |f(re^{it})|\le ((1+r)/(1-r))^{1/p}\|f\|_{H^p}.
\]
Thus \(M_1(r,f)\le(\max |f_r|)^{1-p}M_p(r,f)^p\le C_p(1-r)^{-\gamma}\|f\|_{H^p}\). For a degree-\(n\) polynomial and \(|z|=1\),
\[
(P*f)(z)=\int f(re^{it})P(ze^{-it}/r)\,\frac{dt}{2\pi}.
\]
The exterior maximum principle gives \(\|P(\cdot/r)\|_\infty\le r^{-n}\|P\|_\infty\). Set \(r=e^{-1/n}\) for \(n\ge1\). Degree zero follows from \(|f(0)|\le\|f\|_{H^p}\). This proves the upper multiplier norm bound.

For sharpness let \(f_r(z)=(1-r^2)^{1/p}(1-rz)^{-2/p}\), of Hardy norm one by the Poisson integral. At \(r=e^{-1/n}\), its coefficient of \(z^n\) equals
\[
(1-r^2)^{1/p} r^n\Gamma(n+2/p)/(n!\Gamma(2/p))\asymp_p n^\gamma .
\]
Testing \(P=z^n\) proves the lower norm bound. To demonstrate set noninclusion explicitly, if \(L_0=0\) use the constant function. Otherwise, when the required infimum is zero, choose increasing \(n_j\) with \((n_j+1)^\gamma/L_{n_j}\ge2^{2j/p}\). Then \(f=\sum_j2^{-j/p}f_{\exp(-1/n_j)}\) converges locally uniformly by the Hardy pointwise bound, belongs to \(H^p\) by the \(p\)-triangle inequality and Fatou's lemma, and has nonnegative coefficients. At \(n_j\), its coefficient divided by \(L_{n_j}\) is at least \(c_p2^{j/p}\to\infty\). Thus \(f\notin P_L\).

## \(P_L\) into Hardy space

For bounded \(L\) and \(f\in P_L\), \(\Lambda(P)=(P*f)(1)\) is a bounded functional on analytic polynomials in the supremum norm. Hahn–Banach and Riesz representation give a finite complex measure \(\mu\) with
\[
\Lambda(P)=\int_{\mathbb T}P(\zeta)d\mu(\zeta),\qquad f(z)=\int_{\mathbb T}(1-z\zeta)^{-1}d\mu(\zeta).
\]
For nonzero positive \(\mu\), \(f\) has positive real part, and its principal power \(f^p\) satisfies \(\operatorname{Re}f^p\ge\cos(\pi p/2)|f|^p\). The circular mean of \(\operatorname{Re}f^p\) equals \(\mu(\mathbb T)^p\). Decompose any complex measure into four positive measures and use the \(p\)-triangle inequality. This is the classical Cauchy transform direction.

For unbounded \(L\) select \(n_{j+1}\ge3n_j\ge3\) and \(L_{n_j}\ge j\). Let \(f(z)=\sum_j z^{n_j}\). Each coefficient of a polynomial is bounded by its supremum norm, so
\[
\|P*f\|_\infty\le\#\{j:n_j\le n\}\|P\|_\infty\le L_n\|P\|_\infty.
\]
Set \(S=\sum_jr^{2n_j}\). The normalized circle integrals of \(|f_r|^2\) and \(|f_r|^4\) are respectively \(S\) and at most \(2S^2\), because the lacunary pair sums are unique up to exchanging indices. Paley–Zygmund gives measure at least \(1/8\) where \(|f_r|^2\ge S/2\). Hence \(M_p(r,f)^p\ge(S/2)^{p/2}/8\to\infty\) as \(r\uparrow1\). Both inclusion criteria cannot hold at once because \(\gamma>0\), yielding strictness.

## Power-weight spaces

For \(\beta>0\) and \(L_n=(n+1)^\beta\), the \(P_L\) norm is equivalent to \(\sup_{0<r<1}(1-r)^\beta M_1(r,f)\).

One direction follows from the same degree-\(n\) coefficient identity with \(r=e^{-1/n}\). For the converse use a smooth cutoff \(\eta=1\) on \([0,1]\), zero beyond two, and \(\chi(t)=\eta(t/2)-\eta(t)\). The dyadic partition is \(\eta(k)+\sum_{j\ge0}\chi(k/2^j)=1\) for nonnegative integers \(k\). For \(N=2^j\), the kernel \(K_N(z)=\sum_{k\ge0}\chi(k/N)z^k\) has bounded circle \(L^1\) norm: \(|K_N|\le CN\) and summing second differences gives \(|1-z|^2|K_N(z)|\le C/N\). Integrate the smaller bound.

Let \(f_N=\sum_k a_k\chi(k/N)z^k\). Circle \(L^1\) duality with \(g\) bounded tests against the polynomial with coefficient \(\chi(k/N)\widehat g(-k)\). Its degree is at most \(4N\) and its sup norm at most \(C\|g\|_\infty\) by the kernel \(L^1\) bound (convolution with reflected \(g\)). The pairing is evaluation of the Hadamard product at one. Thus \(M_1(1,f_N)\le C A L_{4N}\). As the block begins at degree \(N\), radial mean monotonicity applied after factoring \(z^N\) gives \(M_1(r,f_N)\le r^N C A L_{4N}\). The low finite block is bounded similarly. Summing,
\[
M_1(r,f)\le C_\beta A(1+\sum_{j\ge0}r^{2^j}2^{j\beta})\le C_\beta' A(1-r)^{-\beta}.
\]
Split at \(2^j\asymp(1-r)^{-1}\); before this scale the terms have geometric growth, and after it exponential decay. This gives the standard mixed-norm identification.

## Related work and scope

The arguments use classical Hardy estimates, Cauchy transforms, lacunary moments and smooth dyadic decompositions (e.g. Duren, *Theory of Hᵖ Spaces*, 1970). The exact connection to the stated Hadamard spaces, for all admissible sequences and p, and the sharp threshold are the claimed contributions. We do not classify relations with every analytic function space or assert absolute priority over all subsequent literature.

## AI Usage

OpenAI Dot developed both inclusion proofs and the power-weight identification, checked the historical source and screened related work.

## AI Reviewers

Independent OpenAI Dot review checked the source definition, Poisson bound, explicit witnesses and block estimates. No external or formal verification is claimed.

[PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
