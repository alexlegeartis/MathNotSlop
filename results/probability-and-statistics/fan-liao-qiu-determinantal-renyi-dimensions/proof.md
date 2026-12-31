# Rényi dimensions of stationary determinantal processes (2019)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract
For every stationary determinantal process on $\mathbb Z$ with measurable symbol $0\le f\le1$, the $L^q$-dimension exists for every real $q>1$. We give a direct finite-block comparison with an error controlled by a weighted tail of the squared Fourier coefficients. Earlier quasilocality and Bernoulli-noise results also imply the qualitative existence assertion. In contrast, the submultiplicativity conjecture posed in the journal version of Fan, Liao and Qiu's paper fails for every $1<q<3/2$, already for two sites.

## Original questions
Let $\mathbb T=\mathbb R/\mathbb Z$, equipped with normalized Lebesgue measure, and let $f:\mathbb T\to[0,1]$ be Borel measurable. Its Fourier coefficients are

$$
 \widehat f(d)=\int_0^1 f(t)e^{-2\pi i dt}\,dt.
$$

Write $\mu_f$ for the stationary determinantal law of binary variables $(X_i)_{i\in\mathbb Z}$ with kernel $K(i,j)=\widehat f(i-j)$; thus for every finite $J\subset\mathbb Z$,

$$
 \mathbb P(X_i=1\ \text{for all }i\in J)
 =\det(K(i,j))_{i,j\in J}.
$$

The law $\mu_f^+$ on the one-sided sequence space has lower and upper $L^q$-dimensions given by the lower and upper limits of

$$
 \frac{\log\int\mu_f^+(B(x,r))^{q-1}\,d\mu_f^+(x)}
 {(q-1)\log r}\qquad(r\downarrow0).
$$

Here the metric is the usual binary ultrametric determined by the length of the common initial segment. [Fan–Liao–Qiu (2019), Theorem 1.5](https://arxiv.org/pdf/1911.04718v1) established equality of these limits for integer $q\ge2$ if either $f\le1/2$ or $f\ge1/2$. They then wrote:

> We conjecture that Theorem 1.5 holds in full generality: that is, it holds for all $f:\mathbb T\to[0,1]$ and all real numbers $q>1$.

*Source: [Fan–Liao–Qiu, arXiv version, p. 3, Remark 1.6](https://arxiv.org/pdf/1911.04718v1#page=3); repeated as Remark 1.3 in the [2022 journal version](https://doi.org/10.1016/j.spa.2022.05.009).*

They also announce a proof for real analytic symbols bounded away from 0 and 1, using Gibbs measures of Hölder potentials. In the journal version they pose a second conjecture, extending Proposition 1.5. For $0\le h\le1$ let $T_N(h)=(\widehat h(i-j))_{i,j=1}^N$, $D_\theta=\operatorname{diag}(\theta_1,\ldots,\theta_N)$, and

$$
 \Sigma_N^{(q)}(h)
 =2^{-N}\sum_{\theta\in\{-1,1\}^N}
       \det(I+D_\theta T_N(h))^q .
$$

The determinants are nonnegative in this range. Their proposition gives $\Sigma_{M+N}^{(q)}(h)\le\Sigma_M^{(q)}(h)\Sigma_N^{(q)}(h)$ for integers $q\ge2$.

> We conjecture that the statement in Proposition 1.5 holds for any real number $q\ge1$.

*Source: [Fan–Liao–Qiu, 2022 journal version, Remark 1.4](https://doi.org/10.1016/j.spa.2022.05.009), immediately after Proposition 1.5.*

We prove the first assertion with a quantitative estimate, and disprove the second. The two assertions have different content: existence of a normalized limit need not follow from exact finite submultiplicativity.

## A finite-block estimate and the dimension limit
For $\theta\in\{-1,1\}^n$ put

$$
 p_n(\theta)=\mathbb P(2X_i-1=\theta_i,\ 1\le i\le n),\quad
 Z_n(f,q)=\sum_{\theta}p_n(\theta)^q,\quad
 A_n(f,q)=\frac{\log Z_n(f,q)}n .
$$

Define

$$
 b_L(f)=4\sum_{d=1}^\infty|\widehat f(d)|^2
                         \min(1,d/L).
$$

In particular $b_L(f)\to0$ as $L\to\infty$ by Parseval's identity and dominated convergence.

**Theorem 1.** For every Borel symbol $f:\mathbb T\to[0,1]$ and every real $q>1$, the limit $P_q(f)=\lim_{n\to\infty}A_n(f,q)$ exists. For every integer $L\ge1$ and every $0<\epsilon<1/2$,

$$
|P_q(f)-A_L(f,q)|
 \le -q\log(1-\epsilon)+\frac{q b_L(f)}{4\epsilon^2}. \tag{1}
$$

If $\epsilon\le f\le1-\epsilon$ almost everywhere, the logarithmic term on the right can be omitted. For general $f$ the error is $O(q b_L(f)^{1/3})$ as $L\to\infty$. The $L^q$-dimension of $\mu_f^+$ is

$$
 \dim_q\mu_f^+=\frac{P_q(f)}{(1-q)\log2}.
$$

*Proof.*

*The cylinder determinant.*
Let $H_n=2T_n(f)-I=T_n(2f-1)$. The cylinder formula of [Fan–Liao–Qiu (2019), (4.41)–(4.44)](https://arxiv.org/pdf/1911.04718v1) is

$$
p_n(\theta)=2^{-n}\det(I+D_\theta H_n). \tag{2}
$$

For completeness, expanding $\prod_{i\in J}(2X_i-1)$ and using the determinantal correlations gives $\mathbb E\prod_{i\in J}(2X_i-1)=\det((H_n)_J)$. Expanding $2^{-n}\mathbb E\prod_{i=1}^n(1+\theta_i(2X_i-1))$ in principal minors proves (2). The Toeplitz matrix $H_n$ is a compression of the operator on $\ell^2(\mathbb Z)$ that is Fourier-conjugate to multiplication by $2f-1$. In particular its operator norm is at most $\|2f-1\|_\infty$.

*Uniformly nondegenerate symbols.*
First suppose $\epsilon\le f\le1-\epsilon$ almost everywhere. Fix $L$ and write $n=kL+r$ with $0\le r<L$. Partition the sites into consecutive blocks of length $L$ and a final remainder of length $r$ if $r>0$. Let $G$ be the block-diagonal part of $H_n$, with $k$ copies of $H_L$ and the possible block $H_r$, and put $E=H_n-G$. Thus $E$ has zero diagonal blocks.

For $s\in[0,1]$, set $H_s=G+sE$ and $M_s=I+D_\theta H_s$. Both $G$ and $H_n$ have norm at most $1-2\epsilon$, and hence so does $H_s$. It follows that

$$
 \|M_s^{-1}\|\le(2\epsilon)^{-1}.
$$

The determinant of $M_s$ is real because $H_s$ is Hermitian and
$\det(I+D_\theta H_s)=\det(I+H_s D_\theta)$. It is strictly positive by the invertible real-determinant homotopy $I+tD_\theta H_s$, $0\le t\le1$, starting at the identity. Thus $g(s)=\log\det M_s$ is well defined, with derivatives

$$
 g'(s)=\operatorname{tr}(M_s^{-1}D_\theta E),\qquad
 g''(s)=-\operatorname{tr}((M_s^{-1}D_\theta E)^2).
$$

Since $M_0^{-1}D_\theta$ is block diagonal, $g'(0)=0$. Also, for every complex matrix $C$,

$$
 |\operatorname{tr}(C^2)|
 \le\sum_{i,j}|C_{ij}||C_{ji}|
 \le\|C\|_{\mathrm{HS}}^2,
$$

where $\|C\|_{\mathrm{HS}}^2=\sum_{i,j}|C_{ij}|^2$. Consequently

$$
 |g''(s)|\le \frac{\|E\|_{\mathrm{HS}}^2}{4\epsilon^2}.
$$

Taylor's formula with integral remainder and (2) yield the following comparison, uniform in every word $\theta$:

$$
\left|\log p_n(\theta)-\sum_B\log p_{|B|}(\theta_B)\right|
 \le\frac{\|E\|_{\mathrm{HS}}^2}{8\epsilon^2}. \tag{3}
$$

Here $B$ runs over the blocks, and $\theta_B$ denotes their corresponding subwords. Exponentiating and summing the $q$th powers over all words, with $Z_0=1$, gives

$$
\left|\log Z_n-k\log Z_L-\log Z_r\right|
 \le \frac{q\|E\|_{\mathrm{HS}}^2}{8\epsilon^2}. \tag{4}
$$

The significance of this estimate is that it compares all the blocks simultaneously. For distance $d\ge1$, there are at most $\min(n,kd)$ pairs $i<j$, $j-i=d$ lying in different blocks: each of the at most $k$ boundaries is crossed by at most $d$ such pairs. Taking both orientations and using $\widehat{(2f-1)}(d)=2\widehat f(d)$ for $d\ne0$, we obtain

$$
\frac{\|E\|_{\mathrm{HS}}^2}{n}
 \le 8\sum_{d\ge1}|\widehat f(d)|^2\min(1,d/L)
 =2b_L(f). \tag{5}
$$

For $q>1$, the elementary bounds $2^{r(1-q)}\le Z_r\le1$ hold. Divide (4) by $n$ and use (5); for fixed $L$ the term $\log Z_r/n$ vanishes and $kL/n\to1$. Therefore both the upper and lower limits of $A_n$ lie within $q b_L(f)/(4\epsilon^2)$ of $A_L$. Their difference is at most $q b_L(f)/(2\epsilon^2)$ for every $L$, and this tends to zero as $L\to\infty$. This proves convergence and the stronger form of (1) for uniformly nondegenerate symbols.

*Arbitrary symbols.*
Independently flip each bit of the process with probability $\epsilon$. Every moment $\mathbb E\prod_{i\in J}(2X_i-1)$ is then multiplied by $(1-2\epsilon)^{|J|}$. By the principal-minor identity used in (2), the resulting law is precisely

$$
 \mu_{f_\epsilon},\qquad f_\epsilon=\epsilon+(1-2\epsilon)f.
$$

This kernel identity is the symmetric case of Borodin's Bernoulli-noise theorem [Borodin (2008), Theorem 2.1](https://www.numdam.org/article/AIHPB_2008__44_1_19_0.pdf). In particular $f_\epsilon$ is uniformly nondegenerate. On the finite space of $n$-bit words, the noise channel is doubly stochastic, so Jensen's inequality for $u^q$ gives $Z_n(f_\epsilon,q)\le Z_n(f,q)$. The no-flips event has probability $(1-\epsilon)^n$; hence each noisy word probability is at least $(1-\epsilon)^n$ times the original one. Taking power sums and logarithms gives the uniform inequalities

$$
A_n(f,q)+q\log(1-\epsilon)
 \le A_n(f_\epsilon,q)\le A_n(f,q). \tag{6}
$$

Since the middle sequence converges for each $\epsilon>0$, the difference between the upper and lower limits of $A_n(f,q)$ is at most $-q\log(1-\epsilon)$. Sending $\epsilon\downarrow0$ proves existence for every $f$.

By (6), both $P_q(f)-P_q(f_\epsilon)$ and $A_L(f,q)-A_L(f_\epsilon,q)$ belong to $[0,-q\log(1-\epsilon)]$. The absolute difference of these two numbers is thus at most $-q\log(1-\epsilon)$. As $b_L(f_\epsilon)=(1-2\epsilon)^2b_L(f)$, the nondegenerate estimate gives (1). For $0<b_L(f)\le1/64$, take $\epsilon=b_L(f)^{1/3}\le1/4$. The inequality $-\log(1-\epsilon)\le4\epsilon/3$ gives

$$
 |P_q(f)-A_L(f,q)|\le \tfrac{19}{12}q\, b_L(f)^{1/3}.
$$

If $b_L(f)=0$, all nonzero Fourier coefficients of $f$ vanish, so the process is i.i.d. and the error is zero.

Finally, at the dyadic scales of the binary ultrametric the integral defining the dimension is exactly the corresponding cylinder power sum, as in [Fan–Liao–Qiu (2019), (4.40)](https://arxiv.org/pdf/1911.04718v1). Open versus closed balls can shift the cylinder length by one, which does not affect the limit. Radii between consecutive dyadic scales are squeezed between those scales. Thus the convergence of $A_n$ gives the asserted dimension, including the deterministic symbols $f=0$ and $f=1$.
∎

## Failure of finite submultiplicativity

**Theorem 2.** For every fixed real $q\in(1,3/2)$ there exists a Borel function $h:\mathbb T\to[0,1]$ such that

$$
 \Sigma_2^{(q)}(h)>\big(\Sigma_1^{(q)}(h)\big)^2.
$$

In particular, Remark 1.4 of the 2022 journal version is false.

*Proof.*

Fix $1<q<3/2$ and choose $a>0$ sufficiently small that $a<1$ and

$$
 \rho:=\frac{\sin(\pi a)}{\pi a}>\sqrt{2(q-1)}.
$$

This is possible since $\rho\to1$ as $a\downarrow0$. For $0<t\le1$, take $h=t\mathbf1_{[-a/2,a/2]}$ on $\mathbb T$ (the arc is interpreted modulo 1). Write $x=ta$ and $y=\rho x$; these are $\widehat h(0)$ and $|\widehat h(1)|$, respectively.

For small $t$, all the determinants in the two relevant sizes are positive. Denote $\Sigma_j^{(q)}(h)$ by $\Sigma_j$. Direct evaluation of the determinants of sizes one and two gives

$$
\begin{aligned}
4(\Sigma_2-\Sigma_1^2)
  ={}&((1+x)^2-y^2)^q-(1+x)^{2q}\\
   &+((1-x)^2-y^2)^q-(1-x)^{2q}\\
   &+2(1-x^2+y^2)^q-2(1-x^2)^q.
\end{aligned} \tag{7}
$$

Set $u=y^2=\rho^2x^2$. Taylor expansion in $u$ shows that the right side of (7), divided by four, is

$$
\begin{aligned}
&-\frac{q u}4
  \left((1+x)^{2(q-1)}+(1-x)^{2(q-1)}
                  -2(1-x^2)^{q-1}\right)\\
 &+\frac{q(q-1)u^2}8
  \left((1+x)^{2(q-2)}+(1-x)^{2(q-2)}
                  +2(1-x^2)^{q-2}\right)
 +O(u^3).
\end{aligned}
$$

The first parenthesis is $4(q-1)^2x^2+O(x^4)$; the second is $4+O(x^2)$. These expansions are valid with bounded remainders for fixed $q$ and $\rho$ and small $|x|$, since all their power-function arguments stay in a compact subinterval of $(0,\infty)$. Substituting $u=\rho^2x^2$ yields

$$
 \Sigma_2-\Sigma_1^2
  =\frac{q(q-1)}2x^4\rho^2
       \big(\rho^2-2(q-1)\big)+O(x^6).
$$

The coefficient of $x^4$ is strictly positive by construction. Thus the difference is positive for all sufficiently small $t>0$. The conjectured inequality already fails at $M=N=1$.
∎
At $q=1$ the power sum is normalized and the inequality holds with equality. The counterexample does not contradict the integer-order proposition, and no sharp cutoff among the larger noninteger orders is asserted.

## Related Work
The elementary cylinder determinant (2) is already given in [Fan–Liao–Qiu (2019), Proposition 3.4, (3.28)–(3.29), p. 7](https://arxiv.org/pdf/1911.04718v1#page=7), following Shirai and Takahashi’s formula (2.1). Fan, Liao and Qiu’s Proposition 3.5, (3.31)–(3.32), and Corollary 3.7 use a block Schur-complement determinant for two separated cylinders; Lemmas 3.8–3.10, pp. 8–10, give the inverse bound and Hilbert–Schmidt estimates in terms of Fourier lag counts. An earlier two-set cylinder comparison under a spectral gap is [Shirai–Takahashi (2003), Lemma 5.5, (5.25), pp. 1552–1553](https://doi.org/10.1214/aop/1055425789). The difference here is the logarithmic determinant estimate (3) for arbitrarily many adjacent blocks at once, followed by (5) and the uniform noise comparison (6). This gives an explicit Fourier-tail bound, rather than only qualitative existence.

In fact the qualitative existence conclusion can also be deduced from earlier results. [Shirai–Takahashi (2003), Theorem 6.2, p. 1555](https://doi.org/10.1214/aop/1055425789) established continuous Gibbs relative energies in the uniformly nondegenerate case; [Lyons–Steif (2003), Section 6, p. 37 of the author’s updated version](https://rdlyons.pages.iu.edu/pdf/dyn.pdf) explicitly explain that every such convolution symbol yields a one-sided quasilocal law; their statement does not require the symbol to be even. Their Theorem 5.16 gives uniform insertion and deletion tolerance in this case. Consequently the conditional probability of each next bit given the entire infinite past has a continuous version, bounded below uniformly by a positive constant. Thus the law, with time reversed to express the past as a one-sided future, is a $g$-measure for a strictly positive continuous normalized function. [Chazottes–Gabrielli (2005), Section 2.1, (2.5), and (3.6), p. 2551](https://arxiv.org/pdf/math/0406083v3) already obtain the logarithmic cylinder power-sum limit for such measures from the topological pressure. The same relation for continuous normalized potentials is explicit in [Abadi–Chazottes–Gallo (2019), Section 7.1, Proposition 7, (58), p. 27](https://arxiv.org/pdf/1902.03441v1#page=27), in their February 2019 preprint (the later journal version [Abadi–Amorim–Chazottes–Gallo (2023)](https://doi.org/10.1017/etds.2022.40) has four authors). In particular the uniformly nondegenerate existence assertion is an earlier consequence. To see the qualitative implication directly, denote the continuous conditional function by $g$. Its logarithm has a modulus $\omega(j)\to0$ when the most recent $j$ bits are fixed. Any finite-past conditional is an average of these infinite-past probabilities. Two such averages sharing the most recent $j$ bits therefore have logarithms differing by at most $\omega(j)$.

By the chain rule, the log ratio of a conditional length-$L$ block probability (given any preceding finite word) to the unconditional block probability is bounded in absolute value by $\sum_{j=0}^{L-1}\omega(j)$. Divide the full word into length-$L$ blocks and a remainder: the per-site error of replacing its probability by the product of those block probabilities is at most $L^{-1}\sum_{j=0}^{L-1}\omega(j)+o(1)$ as the full word length tends to infinity. Taking power sums and then $L\to\infty$ proves the existence assertion for uniformly nondegenerate symbols. The finite-set invariance of determinantal points under the coordinatewise transformation group $GL_2(\mathbb C)^n\rtimes S_n$ was established by [Borodin–Rains (2005), Theorem 4.2, p. 17 of arXiv v2](https://arxiv.org/pdf/math-ph/0409059v2#page=17). Borodin's Theorem 2.1 [Borodin (2008)](https://www.numdam.org/article/AIHPB_2008__44_1_19_0.pdf) gives the independent Bernoulli-noise kernel transformation; this and the elementary estimate (6) remove the ellipticity restriction. These known facts thus supply a qualitative route to Remark 1.6; our direct argument additionally gives the quantitative estimate (1).

[Haydn–Vaienti (2010)](https://doi.org/10.1017/S0143385709000030) and [Cuneo–Raquépas (2024)](https://doi.org/10.1007/s00220-024-04995-8) study existence and large-deviation properties of Rényi entropy under weak mixing or decoupling conditions. [Rousseau (2021)](https://doi.org/10.30757/ALEA.v18-32) and [Barros–Rousseau (2021)](https://doi.org/10.1007/s00023-021-01039-y) connect such entropy rates or generalized dimensions to pattern matching and shortest distances between orbits. This is the context of the application in Fan, Liao and Qiu. [Poinas–Lavancier (2023), Propositions 1–2](https://doi.org/10.1111/sjos.12613) establish asymptotic likelihood approximations under integrability conditions, rather than uniform log ratios for all binary words.

[Najafi–Ramezanpour–Rajabpour (2025), Section II](https://arxiv.org/abs/2403.09874v1) connect sums of powers of principal minors with determinantal processes and Shannon--Rényi entropy for fermionic systems, with special-case and mean-field computations. Their problem is distinct from the present all-symbol finite-block bound. [Dzhalilov–Abdusalomov–Imomaliev (2026/2027), Sections 3–4](https://doi.org/10.15559/26-VMSTA308) use cylinder bounds and mixing to prove dynamical Borel--Cantelli statements for stationary determinantal processes. [Wang (2026)](https://github.com/Yichenyu19/math/blob/63df1bac46a903834013bccb77e5fb85fca1c1bd/preprints/2026-12-29/J0738/J0738.tex), in an unrefereed 2026 preprint, studies almost-sure two-sided quasilocality and the phase-uniqueness criterion of Lyons and Steif, not the Rényi rate or the finite submultiplicativity question.

## AI Usage
OpenAI Dot developed the direct Fourier-tail estimate, the independent-noise reduction of the general case, and the counterexamples to real-order submultiplicativity, and examined the original questions and related literature.

## AI Reviewers
Two independent OpenAI Dot reviewers, one working without the first reviewer’s verdict, checked the exact source questions, the mathematical arguments and the related literature.

[References](refs.bib)
