# Fourier spectral closeness does not transfer subfunctions (2007)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

Two functions on a prime cyclic group can have equal mean and exponentially close Fourier coefficients without admitting a corresponding approximation of their dominated subfunctions. For every sufficiently large prime $p$, we construct $[0,1]$-valued functions $f,g$ of mean $1/2$ whose normalized Fourier difference is smaller than $\exp(-\sqrt{\log p})$, and a function $0\le h\le f$ of mean at least $1/100$ such that every $0\le h_0\le g$ differs from $h$ at a nonzero Fourier frequency by at least $c/(\log p\log\log p)$, for an absolute $c>0$. The construction uses the parity of smoothed signs and an exact lacunary realization on the cyclic group. This refutes Problem 7.7 of Croot and Lev (2007).

## Original question

For a prime $p$ and a function $u:\mathbb F_p\to\mathbb R$, [Croot and Lev (2007), Problem 7.7, p. 24](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=24) use
$$
\widehat u(z)=\sum_{x\in\mathbb F_p}u(x)e^{2\pi ixz/p}.
$$
Fix $\varepsilon\in(0,1]$ and $A,B>0$. Their question asks whether, for all sufficiently large $p$, the assumptions $f,g:\mathbb F_p\to[0,1]$,
$$
\widehat f(0)=\widehat g(0)>\frac{p}{(\log p)^A},
\qquad \max_{z\ne0}|\widehat f(z)-\widehat g(z)|<p e^{-\sqrt{\log p}}
$$
guarantee that each $0\le h\le f$ with $\widehat h(0)\ge\varepsilon\widehat f(0)$ admits $0\le h_0\le g$ satisfying
$$
\max_{z\ne0}|\widehat h_0(z)-\widehat h(z)|<\frac{p}{(\log p)^B}.
$$
They ask, in particular, whether each such $h$ must

> “have a partner function $h_0:\mathbb F_p\to[0,1]$, majorized by $g$, such that the Fourier spectrums of $h$ and $h_0$ are close?”
>
> [Croot–Lev (2007), Problem 7.7, p. 24](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=24); [second author manuscript, p. 25](https://math.haifa.ac.il/seva/Papers/Montpr.pdf#page=25).

The quantitative requirement on $h_0$ involves only *nonzero* frequencies; its mass need not equal that of $h$. This distinction is essential in the proof.

## Result

Write $\widetilde u=\widehat u/p$ and use $\mathbb E_p$ for the uniform average over $\mathbb F_p$.

**Theorem.** There is an absolute constant $c>0$ such that, for every sufficiently large prime $p$, there exist $f,g,h:\mathbb F_p\to[0,1]$ satisfying
$$
\begin{aligned}
&\mathbb E_p f=\mathbb E_p g=\tfrac12,\qquad
\max_z|\widetilde f(z)-\widetilde g(z)|<e^{-\sqrt{\log p}},\\
&0\le h\le f,\qquad \mathbb E_p h\ge\tfrac1{100}.
\end{aligned}
$$
Every function $0\le h_0\le g$ satisfies
$$
\max_{z\ne0}|\widetilde h(z)-\widetilde h_0(z)|
\ge\frac{c}{\log p\,\log\log p}.
$$
This disproves the assertion for $\varepsilon=1/100$, every fixed $A>0$, and $B=2$ (indeed every fixed $B>1$). The rate in this theorem is a lower estimate, not a sharpness claim.

## Proof

Use probability averages on finite cyclic groups and on the torus $\mathbb T=\mathbb R/\mathbb Z$. Let $s(t)=\operatorname{sgn}(\cos 2\pi t)$, assigning any values in $[-1,1]$ at the two zeros. Its Fourier coefficients with the negative-exponential convention on the torus are
$$
c_0=0,\qquad c_k=\frac{2}{\pi k}\sin(\pi k/2)\quad(k\ne0).
$$
In particular $|c_k|\le2/\pi<1$. This formula follows by integrating twice the indicator of the interval $(-1/4,1/4)$ minus one.

Let $n\equiv2\pmod4$ be the least such integer not less than $3\sqrt{\log p}$, and put $K=n^6$, $D=n^8$. Define the Fejér mean
$$
q_K(t)=\sum_{|k|<K}(1-|k|/K)c_k e^{2\pi i k t}.
$$
It is the convolution of $s$ with the nonnegative Fejér kernel $F_K(t)=K^{-1}|\sum_{j=0}^{K-1}e^{2\pi ijt}|^2$, whose integral is one. Hence $q_K$ is real, takes values in $[-1,1]$, and has mean zero. Its nonzero coefficients have magnitude at most $2/\pi$; its Fourier $\ell^1$-norm is at most $C\log K$ for an absolute $C$. We also have
$$
\eta_K:=\int_{\mathbb T}|q_K-s|\le C\frac{\log K}{K}.
$$
One direct justification is the translation estimate $\|s(\cdot-u)-s\|_1\le 8|u|$ for $|u|\le1/2$, since a sign change lies near one of the two jumps. By convolution and Fubini this bounds $\eta_K$ by $8\int_{-1/2}^{1/2}|u|F_K(u)\,du$. The geometric-sum formula and $|\sin \pi u|\ge2|u|$ give $F_K(u)\le\min(K,(4K u^2)^{-1})$; splitting at $1/K$ yields the indicated bound. Consequently $(n+1)\eta_K=o(n^{-2})$.

### 1. Torus parity and a low-spectral-norm separating test

On $\mathbb T^n$ with product probability measure set
$$
P(t)=\prod_{j=1}^n q_K(t_j),\qquad
T(t)=\frac1n\sum_{j=1}^n q_K(t_j).
$$
Write $X_j=s(t_j)$, $\Pi=\prod_j X_j$, $S=\sum_j X_j$, $T_* =S/n$; the $X_j$ are independent symmetric signs. Then $|P|,|T|\le1$, and telescoping gives
$$
\mathbb E|P-\Pi|\le n\eta_K,\qquad \mathbb E|T-T_*|\le\eta_K.
$$
As $x\mapsto x_+=\max(x,0)$ is 1-Lipschitz and both positive parts are bounded by one,
$$
|\mathbb E[P T_+]-\mathbb E[\Pi(T_*)_+]|\le (n+1)\eta_K=o(n^{-2}).\tag{1}
$$
Write $n=2m$, so $m$ is odd. Group the sign vectors by their number $k$ of negative signs. Their parity is $(-1)^k$ and their sum $n-2k$. Only $k<m$ contributes:
$$
\begin{aligned}
\mathbb E[\Pi(T_*)_+]
&=\frac{1}{n2^n}\sum_{k=0}^{m-1}(-1)^k(n-2k){n\choose k}\\
&=2^{-n}\sum_{k=0}^{m-1}(-1)^k
\left({n-1\choose k}-{n-1\choose k-1}\right)\\
&=2^{-n}(-1)^{m-1}\left({n-2\choose m-1}-{n-2\choose m-2}\right)\\
&=\frac{{2m-2\choose m-1}}{m\,2^{2m}}.
\end{aligned}
$$
Here ${a\choose -1}=0$; the third equality follows from the elementary alternating partial-sum identity $\sum_{k=0}^r(-1)^k{N\choose k}=(-1)^r{N-1\choose r}$. Since the largest of the $n-1$ binomial coefficients of row $n-2$ is the central one, ${n-2\choose m-1}\ge2^{n-2}/(n-1)$. Hence
$$
\mathbb E[\Pi(T_*)_+]\ge\frac{1}{2n(n-1)}>\frac1{2n^2}\quad(n>1). \tag{2}
$$
For $m=1$ all identities still hold; the proof only needs asymptotically large $m$. By (1)–(2), $\mathbb E[P T_+] \ge 1/(3n^2)$ for all sufficiently large $n$.

We also need a fixed positive mass of the subfunction, not just its separation. Independence yields $\mathbb E S^2=n$ and $\mathbb E S^4=3n^2-2n$. Hölder (equivalently interpolation of $L^1,L^2,L^4$) gives
$$
\mathbb E|S|\ge\frac{(\mathbb E S^2)^{3/2}}{(\mathbb E S^4)^{1/2}}\ge\sqrt{n/3}.
$$
By symmetry $\mathbb E(T_*)_+\ge1/(2\sqrt{3n})$. Thus
$$
\mathbb E\left[\frac{1+P}{2}T_+\right]
=\tfrac12\left(\mathbb E T_+ +\mathbb E P T_+\right)
\ge\frac1{4\sqrt{3n}}-o(n^{-1/2}).\tag{3}
$$

### 2. Faithful finite cyclic realization

To avoid treating approximate independence as exact, use integer frequencies with a balanced-base injectivity property. Let $R=K(D+1)$ and $b=2R+1$, an integer. Since $n=3\sqrt{\log p}+O(1)$, we have $n\log b=O(n\log n)=o(\log p)$; in particular $b^n<p$ for all sufficiently large primes. Put $a_j=b^{j-1}$, $1\le j\le n$. For $x\in\mathbb F_p$, identify $x$ with its integer representative and set
$$
t_j(x)=a_j x/p\pmod1,\quad
P_p(x)=P(t_1(x),\ldots,t_n(x)),\quad
T_p(x)=T(t_1(x),\ldots,t_n(x)).
$$

The averaging fact is exact: any trigonometric polynomial on $\mathbb T^n$ with each coordinate frequency in $[-R,R]$ has the same integral on $\mathbb T^n$ as its pullback average on $\mathbb F_p$. Indeed, for nonzero integer vector $(k_j)$ in this box, $\sum_j k_j b^{j-1}\ne0$: if $j_0$ is the largest index with nonzero coefficient, its term has magnitude at least $b^{j_0-1}$ and all preceding terms together have magnitude at most $R(b^{j_0-1}-1)/(b-1)=(b^{j_0-1}-1)/2$. Moreover the absolute sum is at most $(b^n-1)/2<p$, so it is nonzero modulo $p$. Every such nonconstant character therefore has zero average, both on $\mathbb T^n$ and on the discrete pullback. Likewise the map of frequency vectors with $|k_j|<K$ to their sums modulo $p$ is injective: the difference of two vectors has coefficients bounded by $2K\le R$, and the preceding argument applies. This last assertion is important for uniform control of **every** Fourier coefficient, rather than only the average.

The polynomial $P(t)$ has all coordinate frequencies in $(-K,K)$. Each coefficient is a product of $n$ coefficients of $q_K$, bounded in magnitude by $(2/\pi)^n$, and its mean is zero. By injectivity, the exact pullback therefore satisfies
$$
\widetilde P_p(0)=0,\qquad \max_z|\widetilde P_p(z)|\le(2/\pi)^n<e^{-\sqrt{\log p}}.\tag{4}
$$
The sign convention on the finite Fourier transform is plus, so each frequency vector contributes to the coefficient indexed by the negative of its integer frequency sum; injectivity and the bound are unchanged. Strictness follows from $3\log(\pi/2)>1$, e.g. $\pi/2>1.5$ and $3\log(1.5)>1$. The same pullback applied to $T(t)$ gives $\widetilde T_p(0)=0$ and, by the triangle inequality over the $n$ summands,
$$
\sum_z|\widetilde T_p(z)|\le C\log K=O(\log n).\tag{5}
$$
For the second moment, frequencies of $T^2$ are bounded coordinatewise by $2K\le R$. Hence exactly
$$
\mathbb E_p T_p^2=\mathbb E T^2
=\frac1n\int_{\mathbb T}q_K(t)^2\,dt\le\frac1n, \tag{6}
$$
since all cross terms vanish by independence and the zero means.

The averages containing $T_+$ need not be trigonometric polynomials, so we transfer these with an explicit uniform polynomial approximation. For $u\in[0,1]$, $g_*(u)=(2u-1)_+$ is 2-Lipschitz. Its Bernstein polynomial of degree $D$ is
$$
B_Dg_*(u)=\sum_{j=0}^Dg_*(j/D){D\choose j}u^j(1-u)^{D-j}.
$$
Thinking of the binomial distribution with parameter $u$, its approximation error is bounded by $2\sqrt{u(1-u)/D}\le D^{-1/2}$. Consequently the polynomial $L_D(v)=B_Dg_*((v+1)/2)$ has degree at most $D$ and $\max_{|v|\le1}|L_D(v)-v_+|\le D^{-1/2}=n^{-4}$. Both $L_D(T)$ and $P L_D(T)$ have coordinate frequencies bounded by $K(D+1)=R$. The exact averaging fact therefore applies to them; decomposing positive-part averages into their polynomial and error terms gives
$$
\begin{split}
|\mathbb E_p (T_p)_+-\mathbb E T_+|&\le2n^{-4},\\
|\mathbb E_p P_p (T_p)_+-\mathbb E P T_+|&\le2n^{-4}.
\end{split}\tag{7}
$$
In particular (1)–(2), (7) imply
$$
\mathbb E_p P_p (T_p)_+\ge\frac1{4n^2}\tag{8}
$$
for all sufficiently large $p$. All degree/frequency inequalities were explicit and hold uniformly for such primes.

### 3. Counterexample and the missing zero coefficient

Define
$$
f=\tfrac12(1+P_p),\quad g=\tfrac12(1-P_p),\quad h=f\,1_{\{T_p>0\}}.
$$
All three have values in $[0,1]$, and $0\le h\le f$. By (4), $\mathbb E_p f=\mathbb E_p g=1/2$; their difference is $P_p$, giving the exact source's strict Fourier closeness. Since $A>0$ fixed, $1/2>(\log p)^{-A}$ eventually. By (3), (7),
$$
\mathbb E_p[f(T_p)_+]\ge\frac1{10\sqrt n}
$$
for all sufficiently large $p$, because $1/(4\sqrt3)>1/10$. By Cauchy–Schwarz and (6),
$$
\left(\mathbb E_p[f(T_p)_+]\right)^2
=\left(\mathbb E_p[h(T_p)_+]\right)^2
\le \mathbb E_p h\ \mathbb E_p[h(T_p)_+^2]
\le\frac{\mathbb E_p h}{n}.
$$
Thus $\mathbb E_p h\ge1/100$, which exceeds $(1/100)\mathbb E_p f=1/200$. No lower mass assumption on $h_0$ is used.

For any $h_0:\mathbb F_p\to[0,1]$ with $h_0\le g$, the pointwise inequality $h_0 T_p\le g(T_p)_+$ holds both on $T_p\ge0$, by domination, and on $T_p<0$, by nonnegativity. Meanwhile $h T_p=f(T_p)_+$. Consequently (8) gives the separating inequality
$$
\mathbb E_p[(h-h_0)T_p]\ge
\mathbb E_p[(f-g)(T_p)_+]
=\mathbb E_p[P_p(T_p)_+]\ge\frac1{4n^2}.
$$
With the normalized finite Fourier convention, the bilinear pairing equals
$$
\mathbb E_p[(h-h_0)T_p]
=\sum_z(\widetilde h(z)-\widetilde h_0(z))\widetilde T_p(-z).
$$
Since $\widetilde T_p(0)=0$ **exactly**, the term $z=0$ disappears irrespective of the mass of $h_0$. By (5) and the triangle inequality,
$$
\max_{z\ne0}|\widetilde h(z)-\widetilde h_0(z)|
\ge\frac{1}{4n^2 C\log K}
\gg\frac1{n^2\log n}
\gg\frac1{\log p\,\log\log p}.
$$
This is eventually strictly larger than $(\log p)^{-2}$. Multiplication by $p$ recovers the original unnormalized convention. Every sufficiently large prime gives a counterexample, and the original question has a negative answer.

## Related Work

Croot's earlier duality argument [Theorem 1, pp. 3–4](https://arxiv.org/pdf/0707.4436v1#page=3) separates balanced functions with prescribed zero Fourier coefficients from functions with small spectral support and a related sign pattern. The general Fourier separation used here is in that tradition. Our construction instead concerns two majorants and a uniform bound at every nonzero frequency.

The dense-model arguments of [Gowers (2010)](https://doi.org/10.1112/blms/bdq018) and [Reingold, Trevisan, Tulsiani and Vadhan (2009)](https://arxiv.org/abs/0806.0381v1) use duality and polynomial approximation of a nonlinear test. In particular, [Prendiville (2017), Theorem 5.1 and proof, pp. 14–15](https://arxiv.org/pdf/1509.09200v1#page=14) uses a positive-part dual test $\psi_+$ and polynomial approximation. For a majorant with Fourier decay of level $\theta$ relative to the fixed cap $1_{[N]}$, that theorem gives a Fourier error of order at most $N\log(1/\theta)^{-3/2}$. Its hypothesis and accuracy are different from those in Problem 7.7; at $\theta=e^{-\sqrt{\log p}}$ the stated rate is weaker than $p/(\log p)^2$. The new ingredient in our counterexample is an explicit parity witness with a positive-part correlation that remains polynomially large in the number of signs, coupled with exact, alias-free Fourier realization on $\mathbb F_p$. The separating test has zero mean, and the subfunction has a fixed positive mass.

[Impagliazzo and McGuire (2021), §§1.4.3–1.4.6](https://doi.org/10.4230/LIPIcs.ITCS.2021.2) give lower bounds and separations for dense-model statements with restricted classes of distinguishers; [Watson (2013)](https://doi.org/10.4230/LIPIcs.STACS.2013.634) studies advice lower bounds for black-box dense-model reductions. These are related quantitative limitations, but neither result is a statement about all characters on a prime cyclic group and arbitrary pointwise caps $f,g$.

Other failures of Fourier uniformity address different properties. [Gowers (2020), Theorem 6 and concluding problem](https://arxiv.org/abs/2004.07598v2) and [Deng, Tidor and Zhao (2025), §1](https://doi.org/10.1017/S0305004125000106) study densities of longer arithmetic progressions, particularly the separate Problem 3.2 of Croot–Lev. [Candela and Szegedy (2018), §1](https://arxiv.org/abs/1509.04485v2) use continuous models for progression-count limits, in connection with Problem 3.1. Their torus-model framework is distinct from the present finite-group realization of a subfunction obstruction. Recent work of [Chow, Prendiville and Vazquez (2026), §1–1.2](https://arxiv.org/abs/2606.02312v1) develops arithmetic regularity as an alternative to transference for mixed-degree Diophantine systems. These results concern different mathematical objectives.

## AI Usage

OpenAI Dot led the research, including the construction, proof, literature search and preparation of this note.

## AI Reviewers

A separate OpenAI Dot reviewer independently checked the original question, the complete Fourier and approximation estimates, and the scope of the related literature. This is not human peer review or formal verification.

## References

1. E. S. Croot III and V. F. Lev, [Open problems in additive combinatorics](https://doi.org/10.1090/crmp/043/10), *Additive Combinatorics*, CRM Proc. Lecture Notes 43, AMS, Providence, RI (2007), 207–233.
2. E. Croot, [An application of linear programming duality to discrete Fourier analysis and additive problems](https://arxiv.org/abs/0707.4436v1), arXiv:0707.4436v1 (2007).
3. W. T. Gowers, [Decompositions, approximate structure, transference, and the Hahn–Banach theorem](https://doi.org/10.1112/blms/bdq018), *Bull. London Math. Soc.* 42(4) (2010), 573–606. [arXiv:0811.3103v1](https://arxiv.org/abs/0811.3103v1).
4. O. Reingold, L. Trevisan, M. Tulsiani and S. Vadhan, [New proofs of the Green–Tao–Ziegler dense model theorem: an exposition](https://arxiv.org/abs/0806.0381v1), *SIGACT News* 40(2) (2009), 50–66.
5. S. Prendiville, [Four variants of the Fourier-analytic transference principle](https://doi.org/10.61091/ojac-1205), *Online J. Anal. Combin.* 12 (2017), Article 5. [arXiv:1509.09200v1](https://arxiv.org/abs/1509.09200v1).
6. R. Impagliazzo and S. McGuire, [Comparing computational entropies below majority (or: when is the dense model theorem false?)](https://doi.org/10.4230/LIPIcs.ITCS.2021.2), ITCS 2021, LIPIcs 185, 2:1–2:20. [arXiv:2011.06166v1](https://arxiv.org/abs/2011.06166v1).
7. T. Watson, [Advice lower bounds for the dense model theorem](https://doi.org/10.4230/LIPIcs.STACS.2013.634), STACS 2013, LIPIcs 20, 634–645.
8. W. T. Gowers, [A uniform set with fewer than expected arithmetic progressions of length 4](https://doi.org/10.1007/s10474-020-01072-z), *Acta Math. Hungar.* 161 (2020), 756–767. [arXiv:2004.07598v2](https://arxiv.org/abs/2004.07598v2).
9. M. Deng, J. Tidor and Y. Zhao, [Uniform sets with few progressions via colourings](https://doi.org/10.1017/S0305004125000106), *Math. Proc. Cambridge Philos. Soc.* 179(1) (2025), 79–103.
10. P. Candela and B. Szegedy, [A continuous model for systems of complexity 2 on simple abelian groups](https://doi.org/10.1007/s11854-018-0037-8), *J. Anal. Math.* 135(2) (2018), 437–471. [arXiv:1509.04485v2](https://arxiv.org/abs/1509.04485v2).
11. S. Chow, S. Prendiville and S. Vazquez, [Arithmetic regularity as an alternative to transference](https://arxiv.org/abs/2606.02312v1), arXiv:2606.02312v1 (2026).
