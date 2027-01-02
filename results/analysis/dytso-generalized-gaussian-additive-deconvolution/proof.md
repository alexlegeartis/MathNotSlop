Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 2277

# No additive deconvolution of super-Gaussians (2017–2018)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First version dated 29 December 2026; revised 2 January 2027.

## Abstract
We prove the negative answer to Dytso et al.'s generalized Gaussian deconvolution question (2017--2018) for all finite $2<q\le p$ and $\alpha>1$, in fact for every positive scale at unequal orders. Salinger asserted the all-scale result in 2023, citing the earlier almost-every-scale argument. Fourier tails and zero theorems handle non-even orders; a reciprocal phase correction gives an integer-spacing obstruction for even orders.

For $p>0$, let $X_p$ have density proportional to $\exp(-|x|^p/2)$, and let $\phi_p$ be its characteristic function. Dytso and coauthors [5, Conjecture 1, p. 5], [2, Conjecture 1, p. 428], [3, Conjecture 2, p. 24] ask whether $\phi_q(\alpha t)/\phi_p(t)$ can be a characteristic function for $2<q\le p<\infty$ and $\alpha>1$, where a candidate characteristic function must extend continuously across any zeros of the denominator. The question concerns each individual scale.

Use the unit-coefficient density $U_p$ proportional to $\exp(-|x|^p)$, and write

$$
F_p(z)=\int_{\mathbb R}e^{-|x|^p}e^{izx}\,dx,\qquad
 Z_p=F_p(0)>0,\qquad \psi_p(z)=F_p(z)/Z_p.
$$

**Theorem 1.** If $p>q>2$, there is no $\beta>0$ such that $\beta U_q$ has the distribution of $U_p+Y$ with $Y$ independent of $U_p$. If $p=q>2$, there is no such decomposition for $\beta>1$.

**Proof.**
### Necessary conditions

For $p>2$, put $r_p=p/(p-1)\in(1,2)$. Young's inequality gives

$$
|z||x|\le |x|^p/p+|z|^{r_p}/r_p
 \le |x|^p/2+|z|^{r_p}.
$$

It follows that

$$
|F_p(z)|\le C_p\exp(|z|^{r_p}),\qquad C_p=\int_{\mathbb R} e^{-|x|^p/2}\,dx\in(0,\infty).
 \tag{1}
$$

The gamma integral gives $0<C_p,Z_p<\infty$. The bound gives all real exponential moments and domination on compact complex disks, with polynomial factors absorbed by the remaining exponential decay. Thus $F_p$ is entire; reflection gives $F_p(-z)=F_p(z)$.

Suppose the additive decomposition holds. Its characteristic-function product on the real axis yields

$$
|\psi_q(\beta t)|\le |\psi_p(t)|. \tag{2}
$$

By independence and Tonelli applied to $e^{v(U_p+Y)}$, every exponential moment of $Y$ is finite: the moment of the sum is finite and that of $U_p$ is finite and positive. The complex product is absolutely integrable, so Fubini gives

$$
\psi_q(\beta z)=\psi_p(z)\mathbb E e^{izY}.
$$

In particular,

$$
F_p(z)=0\quad\Longrightarrow\quad F_q(\beta z)=0,\qquad z\in\mathbb C. \tag{3}
$$

### Non-even orders

The classical expansion of Elkies, Odlyzko and Rush [6, Lemma 10(i), p. 634, Eq. (27)] applies to every fixed positive real exponent. Their frequency convention uses $e^{2\pi iwx}$; substituting $w=t/(2\pi)$, the constant-order term vanishes and the first remaining term gives

$$
t^{p+1} F_p(t)\longrightarrow c_p=2\Gamma(p+1)\sin(\pi p/2),\qquad t\to+\infty. \tag{4}
$$

For even $p$ the right side is zero, also directly by rapid decay of the Fourier transform of a Schwartz function. In the non-even case $c_p\ne0$ because the gamma function is positive for $p+1>0$ and the sine vanishes exactly at even integer orders. Consequently a non-even $F_p$ has no sufficiently large positive real zeros. Moreover $F_p(t)\to0$ as $t\to+\infty$, for all the orders in question.

Suppose $p>q>2$ and $q$ is non-even. Multiplying (2) by $t^{q+1}$ and applying (4) makes its left side converge to $|c_q|/(\beta^{q+1}Z_q)>0$. Its right side equals $t^{q-p} t^{p+1}|F_p(t)|/Z_p$ and tends to zero, a contradiction. This covers both denominator parities, including the earlier even-denominator/non-even-numerator case [5, 2, 3].

If $p=q>2$ is non-even, Dytso et al. [3, Theorem 3, p. 18] show that the characteristic function has a positive zero (indeed a positive-to-negative crossing). The scale change from $X_p$ to $U_p$ preserves the existence of a positive zero. By (3), a positive zero $t_0$ forces $\beta^n t_0$ to be a zero for each natural $n$. For $\beta>1$ these tend to infinity, contradicting (4).

### Non-even denominator and even numerator

If $p>2$ is non-even but $q>2$ is even, (4) and evenness bound all real zeros of $F_p$. Were all zeros real, its zero set would be finite by the identity theorem, since $F_p(0)>0$.

By (1) the order of $F_p$ is at most $r_p<2$. The finite-zero case of Hadamard's factorization theorem [9, Theorem 3.16, p. 92] would give

$$
F_p(z)=P(z)e^{az+b}
$$

for a polynomial $P\ne0$ and $a,b\in\mathbb C$. Multiplying the expressions at $z$ and $-z$ cancels the linear exponential factor:

$$
F_p(z)F_p(-z)=e^{2b}P(z)P(-z).
$$

The polynomial on the right is nonzero at zero, whereas by evenness and (4) its values on the positive real axis tend to zero. A nonzero polynomial cannot tend to zero there. Therefore $F_p$ has a nonreal zero.

On the other hand Pólya's real-zero theorem, in the form stated by Kamimoto [7, Theorem 1.3, pp. 27--28] for $k=0$ (joint work with Ki and Kim; see also [8]), says that the entire Fourier integral of $e^{-x^{2m}}$, $m$ a positive integer, has only real zeros. The exponent $q$ here is $2m$, and $|x|^{2m}=x^{2m}$, so every zero of $F_q$ is real. Multiplication by a positive $\beta$ preserves a nonzero imaginary part; (3) is impossible.

### Positive zeros at even orders

It remains to consider even integer orders $p,q\ge4$. Use the classical indexed zero asymptotic of Senouf [11, Theorem 1.1, pp. 1104--1105, Eqs. (1.5)--(1.7)] with $p=2m$, $m\ge2$, and positive zeros in their increasing order. In our frequency normalization, put

$$
\theta_p=\frac{\pi}{2(p-1)},\quad
 \Lambda_p(t)=p^{-1/(p-1)}t^{r_p}.
$$

With $\mu=(t/p)^{r_p}=\Lambda_p(t)/p$, the real change of variable $x=\mu^{1/p}y$ gives

$$
F_p(t)=\mu^{1/p}\int_{\mathbb R}\exp\!\bigl(\mu(ipy-y^p)\bigr)\,dy.
$$

The integral is exactly Senouf's $F_m(\mu)$. The positive prefactor and increasing frequency change preserve the zeros and their ordering. The leading saddle phase is $\omega_p\Lambda_p(t)+\varphi_p$, where

$$
\omega_p=\frac{p-1}{p}\cos\theta_p,\qquad
 \varphi_p=-\frac{p-2}{2}\theta_p.
$$

The first reciprocal correction has imaginary part

$$
\delta_p=-\frac{(p-2)(2p-1)}{24(p-1)}\sin(p\theta_p)
          =-\frac{(p-2)(2p-1)}{24(p-1)}\cos\theta_p<0.
$$

For completeness, in the coefficient formula of Theorem 1.1 at correction index $j=1$, put $B=p(p-1)/2$. The constraint on its multi-index leaves only $\sigma_2=1$ (when $p\ge4$) or $\sigma_1=2$. The first coefficient in $\mu$ units reduces to

$$
\alpha_{m,1}=\frac{1}{2B}\left[-\frac{3}{2B}\binom p4+
       \frac{15}{8B^2}\binom p3^2\right]
 =\frac{(p-2)(2p-1)}{24p(p-1)}.
$$

Converting $\mu=\Lambda_p/p$ multiplies the coefficient by $p$; its imaginary part is $-p\alpha_{m,1}\sin(p\theta_p)$. Here $p\theta_p=\pi/2+\theta_p$. Senouf's indexed approximation locates the ordered positive zeros, not merely a pointwise cosine expansion. Their increasing positive zeros $t_{p,n}$, indexed from $n=0$, give constants $L_p>0,c'_p\in\mathbb R,D_p>0$ in

$$
z_{p,n}:=t_{p,n}^{r_p}
    =L_p(n+c'_p)+\frac{D_p}{n+c'_p}+O(n^{-2}). \tag{5}
$$

Explicitly, in the $\Lambda_p$ normalization the linear spacing is $\pi/\omega_p$, the offset is $1/2-\varphi_p/\pi$ modulo a fixed integer (allowing for the initial indexing), and the reciprocal coefficient is $-\delta_p/\pi>0$: solving $\omega_p\Lambda+\varphi_p+\delta_p/\Lambda=(k-1/2)\pi+O(\Lambda^{-2})$ gives that coefficient because $\omega_p L_\Lambda=\pi$, where $L_\Lambda=\pi/\omega_p$. Multiplication by $p^{1/(p-1)}$ converts $\Lambda_p$ to $z_{p,n}$, preserving positivity of both coefficients. Equivalently, (5) gives

$$
(z_{p,n}-L_p(n+c'_p))(n+c'_p)\longrightarrow D_p. \tag{6}
$$

Only (6), the strict increasing ordering of positive zeros covering the positive zero set, and $t_{p,n}\to+\infty$ are needed. Any finite change in initial indexing would only alter the offset.

By (3), $\beta t_{p,n}=t_{q,m_n}$ for some natural $m_n$. Strict ordering and $\beta>0$ make $m_n$ strictly increasing and divergent.

*Unequal even orders.* Put $b=r_q/r_p$ and $K=\beta^{r_q}$. Because $p>q>2$, $1<b<2$, and

$$
z_{q,m_n}=K z_{p,n}^b.
$$

Write $z_n=z_{p,n},\ L=L_p,\ x_n=n+c'_p$, and $e_n=z_n-Lx_n$. By (6), $e_n x_n\to D_p$ and $e_n\to0$. For $d_n=z_{n+1}-z_n$ we have $d_n\to L$ and

$$
x_n(d_n-L)=e_{n+1}x_{n+1}-e_nx_n-e_{n+1}\longrightarrow0.
$$

The mean-value theorem supplies $y_n\in(z_n,z_{n+1})$ with

$$
z_{n+1}^b-z_n^b=b y_n^{b-1}d_n.
$$

Here $y_n/x_n\to L$, $y_n\to\infty$, and $0<y_{n+1}-y_n<d_n+d_{n+1}$, so the last difference is bounded. Set $v_n=bL y_n^{b-1}$. We have $v_n\to\infty$ and $v_{n+1}-v_n\to0$ by a second mean-value application, because the derivative of $y^{b-1}$ is $(b-1)y^{b-2}\to0$. Moreover

$$
z_{n+1}^b-z_n^b-v_n
 =b[x_n(d_n-L)](y_n/x_n)y_n^{b-2}\longrightarrow0.
$$

By the $q$-equation (6), $Kz_n^b-L_q(m_n+c'_q)\to0$. Taking differences gives

$$
m_{n+1}-m_n=(K/L_q)v_n+o(1).
$$

The integer first differences therefore tend to infinity, but their successive differences tend to zero. Since these second differences are integers, they are eventually zero. That would make the first differences eventually constant, a contradiction.

*Equal even orders.* Set $p=q$ and $A=\beta^{r_p}>1$. Write $z_n=z_{p,n}$, $L=L_p,c=c'_p,D=D_p$. Thus $z_{m_n}=A z_n$ exactly. From (6),

$$
m_n+c=A(n+c)+o(1).
$$

Consequently the integer first differences $m_{n+1}-m_n$ tend to $A$. A convergent sequence of integers is eventually constant, so $m_n=An+B$ eventually. Comparing with the preceding estimate shows $B=(A-1)c$, giving the eventual exact equality $m_n+c=A(n+c)$. But now

$$
(z_{m_n}-L(m_n+c))(m_n+c)
   =A^2(z_n-L(n+c))(n+c).
$$

By (6) the left side tends to $D$ and the right side to $A^2D$. This contradicts $D>0$ and $A>1$. The nonzero reciprocal correction, not merely the leading spacing, excludes the exceptional integer dilations.

### Returning to the original conjecture

For a coefficient $a>0$, the density proportional to $e^{-a|x|^p}$ is the law of $a^{-1/p}U_p$, by the real change of variable $y=a^{1/p}x$ in both the Fourier integral and its normalizing integral. In particular $X_p$ has the distribution of $2^{1/p}U_p$.

A characteristic function agreeing with the quotient in the question wherever the denominator is nonzero gives the product identity there. Since $\phi_p$ is a nonzero entire function restricted to the real axis, its zeros are isolated; by continuity the product identity holds on the whole real axis, including its zeros. Characteristic functions distinguish probability measures, so it is exactly an additive decomposition with an independent remainder (realize the sum on a product probability space). Applying the change of scale gives the normalized decomposition with

$$
\beta=\alpha\,2^{1/q-1/p}.
$$

If $p>q$ this is positive, which is all the stronger theorem needs; if $p=q$ it is $\alpha>1$. Hence no such characteristic function exists, exactly resolving the finite-order conjecture. The identity at $p=q,\alpha=1$, the limiting uniform distribution at infinite order, and the separate multiplicative scale-mixture problem are outside the claim. □

## Related work and scope
Dytso et al.\ [3, Theorem 6 and Appendix K] exclude almost every scale for strictly unequal orders by counting the possible zeros that cancel a fixed denominator zero. Failure of self-decomposability does not exclude validity at an individual scale. The ICSEE sequel [4, Theorem 6, §V] repeats the almost-every-scale result. Both negative clauses as printed include equal orders at $\alpha=1$, where the quotient extends as 1. Salinger [10, Theorem 2.22, p. 35] asserts the all-scale result, but the stated proof refers to Appendix K alone, which does not eliminate exceptional scales. We claim no firstness.

The earlier Open Math Agents proof [1] (dynamicwebpaige, merged 10 December 2026) treats infinite divisibility ($p\le1$ or $p=2$), not a fixed-scale remainder. Its [normalization and final theorem](https://github.com/lefttosolve2/open-math-agents/blob/fc20d60920cfaf0693001813c98d73b7e0d975aa/proofs/mo-166272.lean) were inspected, not independently replayed or imported.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/f77b120d93ea1da1d3df0a622b35b2adc7d5b5eb/results/analysis/dytso-generalized-gaussian-additive-deconvolution/lean) verifies the full theorem using five established results: Fourier tail (Elkies–Odlyzko–Rush), positive zero (Dytso et al.), finite-zero Hadamard factorization, Pólya real zeros and Senouf's indexed asymptotic. All 17 modules were independently replayed; 95 audited declarations depend only on standard Lean axioms.

## AI Usage
OpenAI Dot developed the all-scale proof and formalized the revised argument.

## AI Reviewers
A separate OpenAI Dot review checked the proof, scope, sources and classical inputs and independently replayed all 17 modules.

## Revision history
The case analysis and spacing mechanism are retained, using classical zero asymptotics and direct integer differences. See the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/dytso-generalized-gaussian-additive-deconvolution/note.pdf).

## References

[1] dynamicwebpaige (Antigravity). [Open Math Agents: PR 241682, MO166272](https://github.com/lefttosolve2/open-math-agents/pull/241682). Lean development, 2026.

[2] Alex Dytso, Ronit Bustin, H. Vincent Poor, and Shlomo Shamai. On additive channels with generalized Gaussian noise. *2017 IEEE International Symposium on Information Theory (ISIT)*, pp. 426–430, 2017.
[doi:10.1109/ISIT.2017.8006563](https://doi.org/10.1109/ISIT.2017.8006563)

[3] Alex Dytso, Ronit Bustin, H. Vincent Poor, and Shlomo Shamai. Analytical properties of generalized Gaussian distributions. *Journal of Statistical Distributions and Applications*, 5:Article 6, 2018.
[doi:10.1186/s40488-018-0088-5](https://doi.org/10.1186/s40488-018-0088-5)

[4] Alex Dytso, Ronit Bustin, H. Vincent Poor, and Shlomo Shamai. On lossy compression of generalized Gaussian sources. *2018 IEEE International Conference on the Science of Electrical Engineering in Israel (ICSEE)*, 2018.
[doi:10.1109/ICSEE.2018.8646192](https://doi.org/10.1109/ICSEE.2018.8646192)

[5] Alex Dytso, Ronit Bustin, H. Vincent Poor, Daniela Tuninetti, Natasha Devroye, and Shlomo Shamai. [Some results on the generalized Gaussian distribution](https://devroye.lab.uic.edu/wp-content/uploads/sites/570/2019/09/Dytso_ITA2017.pdf). Information Theory and Applications Workshop manuscript, 2017.

[6] N. D. Elkies, A. M. Odlyzko, and J. A. Rush. On the packing densities of superballs and other bodies. *Inventiones Mathematicae*, 105:613–639, 1991.
[doi:10.1007/BF01232282](https://doi.org/10.1007/BF01232282)

[7] Joe Kamimoto. [Some approximations on $L^1(\mathbb R^n)$](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1090-4.pdf). *RIMS Kôkyûroku*, 1090:26–32, 1999.

[8] Joe Kamimoto, Haseo Ki, and Young-One Kim. On the multiplicities of the zeros of Laguerre–Pólya functions. *Proceedings of the American Mathematical Society*, 128(1):189–194, 2000.
[doi:10.1090/S0002-9939-99-04970-9](https://doi.org/10.1090/S0002-9939-99-04970-9)

[9] Curtis T. McMullen. [Advanced complex analysis](https://people.math.harvard.edu/~ctm/home/text/class/harvard/101/22/html/www/math213a/home/course/course.pdf). Harvard Math 213a course notes, 2 December 2026 version, 2026.

[10] Željka Salinger. [Stochastic models for increments of EEG recordings using heavy-tailed and multimodal diffusions](https://orca.cardiff.ac.uk/id/eprint/166187/2/Salinger_thesis_corr2.pdf). PhD thesis, Cardiff University, December 2023.

[11] David Senouf. Asymptotic and numerical approximations of the zeros of Fourier integrals. *SIAM Journal on Mathematical Analysis*, 27(4):1102–1128, 1996.
[doi:10.1137/S0036141094272216](https://doi.org/10.1137/S0036141094272216)
