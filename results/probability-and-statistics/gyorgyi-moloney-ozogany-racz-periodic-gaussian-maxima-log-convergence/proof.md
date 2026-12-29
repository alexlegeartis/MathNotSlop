# Logarithmic convergence of maxima of periodic Gaussian signals (2006)

Györgyi, Moloney, Ozogány and Rácz asked in 2006 whether the maximum relative height of a weakly correlated periodic Gaussian $1/f^\alpha$ signal approaches the Gumbel law more slowly than logarithmically. We prove that, for every fixed $0\leq\alpha<1$, the Kolmogorov distance after centering and scaling by the actual mean and standard deviation is asymptotic to a positive constant divided by $\log N$. The leading standardized distribution correction and skewness deficit coincide with those of independent Gaussian maxima. Uniform estimates on the cyclic Fourier correlations and a classical normal comparison inequality yield a polynomial error between the correlated and independent maximum distributions; tail estimates transfer their moments.

## The question

In their study of Gaussian periodic signals with power spectrum $1/f^\alpha$, the authors of ([Györgyi et al. (2007)](https://arxiv.org/abs/cond-mat/0610463v1)) asked on p. 2 of the 2006 preprint whether convergence in the weak-correlation regime is slower than logarithmic. The two consecutive ranges printed there are both $0\leq\alpha<0.5$; Section IV and Figure 3 distinguish $\alpha\leq0.5$ from larger $\alpha<1$. We treat the entire fixed range $0\leq\alpha<1$, in the model of equations (2)–(6), with the maximum over the $N$ sampled values and the mean and variance scaling of equations (15)–(16).

Let $W$ have standard Gumbel distribution $G(w)=\exp(-e^{-w})$, and put $g=G'$, $m=\mathbb E W$, $v=\operatorname{Var}W$, $s=\sqrt v$, and $m_j=\mathbb E(W-m)^j$. Thus $m$ is Euler's constant, $v=\pi^2/6$, $m_3=2\zeta(3)$ and $m_4=3v^2+\pi^4/15$.

## Main result

Let $M_N$ be the maximum relative height of the zero-mode-free periodic Gaussian signal on its grid of $N$ points, divided by its deterministic one-point standard deviation. Set $Z_N=(M_N-\mathbb E M_N)/\sqrt{\operatorname{Var}M_N}$.

**Theorem.**
For every fixed $0\leq\alpha<1$, as even $N$ tends to infinity,
$$
 \mathbb P(Z_N\leq x)=G(m+sx)+\frac{Q(x)}{2\log N}+o((\log N)^{-1}),
 \qquad
 Q(x)=\frac{g(m+sx)}{2}
 \left[v(x^2-1)-\frac{m_3}{s}x\right],
$$
uniformly for real $x$. Moreover,
$$
 \mathbb E Z_N^3=\frac{m_3}{v^{3/2}}-\frac{C}{\log N}
       +o((\log N)^{-1}),\qquad
 C=\frac{3}{4v^{3/2}}\left(m_4-v^2-\frac{m_3^2}{v}\right)>0.
$$
In particular, the Kolmogorov distance is asymptotic to
$\|Q\|_\infty/(2\log N)$ and the skewness deficit to $C/\log N$.


## Uniform bounds on the cyclic correlations

Write $N=2n$. At grid point $j$, the real signal is
$$
 H_j=2\operatorname{Re}\sum_{k=1}^{n-1}c_k e^{2\pi i k j/N}
        +c_n(-1)^j .
$$
Under the quadratic action in ([Györgyi et al. (2007)](https://arxiv.org/abs/cond-mat/0610463v1)), the $c_k$ for $k<n$ are independent circular complex Gaussians and $c_n$ is an independent real Gaussian. If the common coefficient of the action is $A>0$, the real and imaginary parts of $c_k$ have variance $(2Ak^\alpha)^{-1}$ and the real Nyquist coefficient has variance $(2An^\alpha)^{-1}$. Consequently, after normalizing to one-point variance one, the cyclic correlation is
$$
 r_N(d)=\frac{1}{S_N}\sum_{k=1}^{N-1} w_k\cos(2\pi kd/N),\quad
 S_N=\sum_{k=1}^{N-1} w_k,
$$
where $w_k=\min(k,N-k)^{-\alpha}$ except $w_n=n^{-\alpha}/2$. Any fixed positive endpoint convention gives the same estimates. The zero Fourier mode is omitted, so the normalized grid values sum to zero and $M_N\geq0$.

Integral comparison gives $S_N\asymp N^{1-\alpha}$, with constants allowed to depend on the fixed $\alpha$. Thus $w_k/S_N\geq c/N$ for every $k\neq0$, for some $c>0$. For $d\not\equiv0\pmod N$ the sum of the cosines over $0\leq k<N$ is zero. It follows that
$$
 1-r_N(d)\geq c,\qquad 1+r_N(d)\geq c(1-2/N).
$$
In particular, $|r_N(d)|\leq\rho<1$ for all large $N$ and all $d\neq0\bmod N$.

Put $D=\min(d,N-d)$ and $\beta=1-\alpha>0$. In the sum over $k<n$, split at $L=\min(n-1,\lfloor N/D\rfloor)$. The initial segment has absolute value at most $CL^{1-\alpha}$. A geometric sum over any interval has absolute value at most $2/|1-e^{2\pi i d/N}|\leq C N/D$; Abel summation therefore bounds the remaining weighted sum by $C(N/D)L^{-\alpha}$ when nonempty. The exceptional endpoint contributes $O(N^{-\alpha})$. Dividing by $S_N$ and pairing the conjugate frequencies proves
$$
 |r_N(d)|\leq C D^{-\beta}.
 \tag{1}
$$
If $L=n-1$, $D$ is bounded and the estimate follows immediately from $|r_N(d)|\leq1$.

## Comparison with independent maxima

Let $I_N$ be the maximum of $N$ independent standard normal variables, with normal distribution function $\Phi$ and upper tail $\overline\Phi$. The finite-dimensional normal comparison inequality ([Li–Shao (2002)](https://doi.org/10.1007/s004400100176), Corollary 2.1) gives
$$
 \left|\mathbb P(M_N\leq u)-\Phi(u)^N\right|
 \leq \frac14\sum_{i<j}|r_N(i-j)|
     \exp\left(-\frac{u^2}{1+|r_N(i-j)|}\right).
 \tag{2}
$$
Singularity from the omitted zero mode is harmless by Gaussian regularization and passage to the limit.

Choose $a>0$ with $1+a<2/(1+\rho)$, then choose $\eta>0$ so small that
$$
 1+a<\frac{2(1-\eta)}{1+\rho},
 \qquad 2\eta<a\beta .
$$
For $u\geq u_0=\sqrt{2(1-\eta)\log N}$ there are $O(N^{1+a})$ pairs with cyclic distance at most $N^a$. Their contribution to (2) is
$O(N^{1+a-2(1-\eta)/(1+\rho)})$. The other pairs contribute
$O(N^{2-a\beta-2(1-\eta)+o(1)})$ by (1). Both are polynomially small. At $u_0$, the independent distribution function is at most
$\exp(-cN^\eta/\sqrt{\log N})$ by the normal tail inequality. Monotonicity then deals with $u<u_0$. Thus for some $\delta>0$,
$$
 \sup_u|\mathbb P(M_N\leq u)-\mathbb P(I_N\leq u)|
      =O(N^{-\delta}).
 \tag{3}
$$

Let $b=b_N$ solve $N\overline\Phi(b)=1$, so $b^2\sim2\log N$. Write
$T_N=b(M_N-b)$ and $T_N^0=b(I_N-b)$. Equation (3) holds for these variables too. For $t\geq0$, shifting the normal density and applying the union bound gives
$$
 \mathbb P(T_N>t),\ \mathbb P(T_N^0>t)
 \leq N\overline\Phi(b+t/b)
 \leq e^{-t-t^2/(2b^2)}\leq e^{-t}.
$$
The lower tail of $T_N$ vanishes beyond $t=b^2$. For $t=b^2+bu$, $u\geq0$, the independent lower tail is at most
$\Phi(-u)^N\leq 2^{1-N}\Phi(-u)$.
For every fixed positive integer $p$, integrate the lower-tail difference up to $b^2$ using (3), and beyond it using the last bound. Integrate the upper-tail difference up to $K\log N$ using (3), and beyond it using $e^{-t}$, taking $K>\delta+1$. The tail integral formula for moments proves
$$
 \left|\mathbb E T_N^p-\mathbb E (T_N^0)^p\right|
  = O\bigl(N^{-\delta'}(1+\log N)^p\bigr)
 \tag{4}
$$
for some $\delta'>0$. This also holds for absolute moments.

## First-order expansion for independent Gaussian maxima

Put $\varepsilon=b^{-2}$ and $A(y)=y+y^2/2$. The normal tail expansion
$$
 \overline\Phi(z)=\frac{e^{-z^2/2}}{\sqrt{2\pi}z}
                  (1-z^{-2}+O(z^{-4}))
$$
implies, by subtracting logarithms at $b+y/b$ and $b$,
$$
 \log\{N\overline\Phi(b+y/b)\}
   =-y-\varepsilon A(y)+O(\varepsilon^2(1+|y|)^2).
 \tag{5}
$$
This holds uniformly on each window $|y|\leq 2K\log\log N$ with fixed $K$. Expanding $(1-\overline\Phi)^N$ as $\exp(-N\overline\Phi)$ there introduces only $O(N^{-1}(\log N)^{O(K)})$. Taylor expansion of $G$ gives
$$
 \mathbb P(T_N^0\leq y)=G(y)+\varepsilon A(y)g(y)+o(\varepsilon)
 \tag{6}
$$
uniformly for $|y|\leq K\log\log N$, since the Taylor error is $O(\varepsilon^2(1+\log\log N)^4)$. For sufficiently large fixed $K$, the right tail is at most $(\log N)^{-K}$ for both variables, and (5) at the left endpoint bounds the left tail by $\exp(-c(\log N)^K)$. The function $A(y)g(y)$ tends to zero at both ends. Hence (6) holds uniformly on the whole line and (3) transfers it to $T_N$.

For moments use a coupling. Let $E$ be exponential of mean one and $W=-\log E$. Since $e^{-E}$ is uniform on $(0,1)$, $I_N$ has the law of $\Phi^{-1}(e^{-E/N})$. On this coupling,
$$
 N\overline\Phi(b+T_N^0/b)=N(1-e^{-E/N}).
$$
On $|W|\leq K\log\log N$, the logarithm of the right side is
$-W+O((\log N)^K/N)$. Monotonicity and (5) locate the inverse in $|T_N^0|\leq2K\log\log N$. Substitution in (5), first estimating the difference from $W$ and then using the quadratic form of $A$, yields
$$
 T_N^0=W-\varepsilon A(W)
       +O\bigl(\varepsilon^2(1+\log\log N)^3+(\log N)^K/N\bigr).
 \tag{7}
$$

To justify moments, for $0\leq t\leq b^2/2$ the normal tail inequalities yield
$$
 N\overline\Phi(b-t/b)\geq c e^{t-t^2/(2b^2)}\geq c e^{3t/4}.
$$
Hence $\mathbb P(T_N^0\leq-t)\leq\exp(-c e^{3t/4})$ there. Up to $b^2$ use monotonicity at $b^2/2$, and beyond $b^2$ the preceding exponentially small bound. Together with the upper tail bound, this gives uniformly bounded moments of every fixed order. The same holds for $W-\varepsilon A(W)$. The probability of the omitted event in (7) is at most $(\log N)^{-K}+\exp(-(\log N)^K)$. By Hölder's inequality and the uniform $2p$ moments, its contribution in $L^p$ is $O((\log N)^{-K/(2p)})$. Taking $K>4p$ shows that (7) holds with remainder $o(\varepsilon)$ in every fixed $L^p$. By (4), the first-order moment expansion of $T_N$ is also the one of $W-\varepsilon A(W)$.

## Standardization and skewness

Set $\overline A=\mathbb E A(W)=m+(m^2+v)/2$ and $c=1+m$. If $U=W-m$, then the centered first-order correction is $-cU-(U^2-v)/2$. The moment expansion proved above gives
$$
 \begin{aligned}
 \mathbb E T_N&=m-\varepsilon\overline A+o(\varepsilon),\\
 \operatorname{Var}T_N&=v+\varepsilon V_1+o(\varepsilon),
 &V_1&=-2cv-m_3,\\
 \mathbb E(T_N-\mathbb E T_N)^3&=m_3+\varepsilon C_1+o(\varepsilon),
 &C_1&=-3cm_3-\tfrac32(m_4-v^2).
 \end{aligned}
$$
The actual standard deviation of $T_N$ is
$s+\varepsilon V_1/(2s)+o(\varepsilon)$. Standardizing $T_N$ is equivalent to standardizing $M_N$. Applying (6) at its mean plus $x$ times its standard deviation, with $y=m+sx$, gives
$$
 \mathbb P(Z_N\leq x)
 =G(y)+\varepsilon g(y)\bigl(A(y)-\overline A+V_1x/(2s)\bigr)+o(\varepsilon).
$$
Uniformity follows because the first two derivatives of $G$ multiplied by any fixed polynomial of their argument are bounded; the same property for the derivative of $Ag$ justifies replacing its affine argument uniformly. The bracket equals
$v(x^2-1)/2-m_3 x/(2s)$. Since $\varepsilon\sim(2\log N)^{-1}$ and $Q(0)=-vg(m)/2\neq0$, the asserted distribution and Kolmogorov asymptotics follow.

Finally, expansion of the third standardized moment gives
$$
 \begin{aligned}
 \mathbb E Z_N^3
 &=\frac{m_3}{v^{3/2}}+
 \frac{\varepsilon}{v^{3/2}}\left(C_1-\frac{3m_3V_1}{2v}\right)+o(\varepsilon)\\
 &=\frac{m_3}{v^{3/2}}-
 \frac{3\varepsilon}{2v^{3/2}}\left(m_4-v^2-\frac{m_3^2}{v}\right)+o(\varepsilon).
 \end{aligned}
$$
The parenthesis is strictly positive by the covariance Cauchy–Schwarz inequality for $U$ and $U^2-v$: equality would make $U$ satisfy a quadratic polynomial almost surely, impossible for a continuous Gumbel variable. This proves the theorem.

## Relation to earlier work

The logarithmic rate for independent Gaussian maxima is classical ([Hall (1979)](https://doi.org/10.2307/3212912)). Rootzén ([Rootzén (1983)](https://doi.org/10.2307/1426982)) and Barbe and McCormick ([Barbe–McCormick (2004)](https://doi.org/10.1016/j.spa.2003.12.001)) studied rates or second-order expansions for a stationary sequence (in the latter case an infinite moving-average sequence). Hüsler and Kratz ([Hüsler–Kratz (1994)](https://doi.org/10.6028/jres.099.051)) used a linear-lag correlation envelope in Poisson approximation; it does not directly cover the wrapped neighbors of the cyclic array. Here the correlations themselves depend on the sample size. The normal comparison inequality is classical; the relevant step is the uniform cyclic Fourier estimate followed by the moment and standardization analysis.

The authors' 2008 finite-size study ([Györgyi et al. (2008)](https://arxiv.org/abs/0712.3993)) derives independent shape corrections and compares them numerically with weakly correlated periodic signals, observing deviations above $\alpha\approx0.5$. Their subsequent work ([Györgyi et al. (2010)](https://arxiv.org/abs/1004.0642)), p. 15 of the preprint, asks whether these corrections persist for sufficiently weakly correlated systems. Moloney, Ozogány and Rácz ([Moloney et al. (2011)](https://arxiv.org/abs/1109.5360)) also describe the convergence as logarithmically slow, referring back to the earlier studies. The theorem supplies a proof of the precise leading asymptotic in the specified periodic model, not a result about arbitrary weakly dependent sequences or a separate answer to the broader 2010 question. In particular, it does not cover $\alpha=1$, $\alpha$ varying with $N$, continuous maxima between grid points, or convergence in a density norm.

## AI Usage

Research was led by OpenAI Dot, including derivation and preparation.

## AI Reviewers

An independent OpenAI Dot research agent checked the proof, exact original statement and related literature. No human or formal verification is asserted.
