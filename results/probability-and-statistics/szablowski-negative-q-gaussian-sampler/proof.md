# Uniformly efficient exact sampling of negative q-Gaussians (2009)

**Abstract.** Szabłowski asked for an efficient method of sampling the continuous $q$-Hermite Gaussian law as $q$ approaches $-1$. We transform its Jacobi series into a sum of Gaussian images and derive a uniform rejection envelope. For every $-1<q\le-e^{-1}$, the resulting exact sampler uses at most 13 independent uniform random variables in expectation, with a uniform bound on the expected number of elementary real-valued operations. The acceptance decision uses a geometrically convergent certified series. The result is in the real-variable sampling model; we do not claim a uniform finite-precision runtime bound.

## The question

For $-1<q<1$, the continuous $q$-Hermite Gaussian law has support $[-2/\sqrt{1-q},2/\sqrt{1-q}]$ and density

$$
 f_H(x\mid q)=
 \frac{\sqrt{1-q}\,(q;q)_\infty}
      {2\pi\sqrt{4-(1-q)x^2}}
 \prod_{k=0}^\infty\bigl((1+q^k)^2-(1-q)x^2q^k\bigr),
 \tag{1}
$$

where $(a;q)_\infty=\prod_{k=0}^\infty(1-aq^k)$. This is the density in ([Szabłowski (2009)](https://arxiv.org/abs/math/0510153v5), p. 1 of the preprint), not the different $q$-Gaussian family used in statistical mechanics. At $q=-1$ the law is the fair distribution on $\{-1,1\}$. The original rejection procedure becomes inefficient when $q$ approaches $-1$; the author also reports difficulty with inversion. The final version asks:
> “Thus there is still an open question to generate efficiently observations from $f_H$ for values close to $-1$.”
See ([Szabłowski (2009)](https://arxiv.org/abs/math/0510153v5), Section 3), [arXiv:math/0510153v5, p. 7 (25 May 2009)](https://arxiv.org/pdf/math/0510153v5#page=7). We give an exact sampling procedure whose expected number of uniform random variables and elementary real-valued operations stays bounded as $q$ approaches $-1$.

## A Gaussian image representation

Set $q=-e^{-t}$, with $0<t\le1$. Substitute $x=2\cos\theta/\sqrt{1-q}$, $0<\theta<\pi$, and put $z=e^{2i\theta}$. The absolute Jacobian is $2\sin\theta/\sqrt{1-q}$. Each product factor in (1) becomes $|1-q^kz|^2$, so the density of $\theta$ is

$$
 w_t(\theta)=\frac{(q;q)_\infty(z;q)_\infty(z^{-1};q)_\infty}{2\pi}.
$$

It is symmetric under $\theta\mapsto\pi-\theta$. Thus conditioning on $x>0$ gives the density $2w_t(\theta)$ on $(0,\pi/2)$. With the change of variable $v=2\theta-\pi/2$, the conditional density becomes

$$
 h_t(v)= w_t(\pi/4+v/2),\qquad -\pi/2<v<\pi/2,
$$

and is zero elsewhere. The factor two from conditioning is canceled by the derivative $d\theta/dv=1/2$. Sampling $h_t$ and an independent fair sign therefore samples the full symmetric law.

Write $g_t(v)=(2\pi t)^{-1/2}e^{-v^2/(2t)}$ for the centered normal density of variance $t$. We show that its ratio with $h_t$ has a particularly rapidly convergent series, uniformly on the support. The Jacobi triple product, in the form used in ([Szabłowski (2009)](https://arxiv.org/abs/math/0510153v5), Section 4), gives

$$
 S=(q;q)_\infty(z;q)_\infty(q/z;q)_\infty
 =\sum_{k\in\mathbb Z}(-1)^kq^{k(k-1)/2}z^k.
$$

Then $w_t(\theta)=(1-z^{-1})S/(2\pi)$. Since $q=-e^{-t}$, the sign in the series is

$$
 (-1)^{k(k+1)/2}=\sqrt2\cos(\pi k/2+\pi/4).
$$

Set $u=k-1/2$, so the cosine becomes $-\sin(\pi u/2)$ and the remaining exponential factor is $e^{t/8}e^{-tu^2/2}e^{i\theta}e^{2i\theta u}$. Pairing $u$ and $-u$ cancels the real cosine component:

$$
 S=-i\sqrt2\,e^{t/8}e^{i\theta}
 \sum_{u\in\mathbb Z+1/2}e^{-tu^2/2}
 \sin(\pi u/2)\sin(2\theta u).
$$

Multiplying by $1-z^{-1}=2ie^{-i\theta}\sin\theta$ and using the product-to-sum identity yields

$$
 w_t(\theta)=\frac{\sqrt2\,e^{t/8}\sin\theta}{2\pi}
 \bigl[A_t(2\theta-\pi/2)-A_t(2\theta+\pi/2)\bigr],
$$

where $A_t(s)=\sum_{u\in\mathbb Z+1/2}e^{-tu^2/2}\cos(su)$.

Poisson summation on the half-integer lattice gives

$$
 A_t(s)=\sqrt{\frac{2\pi}{t}}\,
 \sum_{m\in\mathbb Z}(-1)^m e^{-(s-2\pi m)^2/(2t)}.
$$

Indeed, with Fourier transform convention $e^{-2\pi i\xi u}$, the transform of $e^{-tu^2/2}e^{isu}$ is $\sqrt{2\pi/t}\,e^{-(s-2\pi\xi)^2/(2t)}$. Translation of the lattice by $1/2$ inserts the factor $e^{\pi i m}=(-1)^m$. All series converge absolutely for $t>0$.

In $A_t(v)$ use the index $\ell=2m$; in the subtracted $A_t(v+\pi)$ use $\ell=2m-1$. For odd $\ell=2m-1$, the coefficient $-(-1)^m$ equals $(-1)^{\lfloor\ell/2\rfloor}$, also for negative $\ell$. Dividing out the central Gaussian factor gives, on $|v|<\pi/2$,

$$
 \frac{h_t(v)}{g_t(v)}
 =\sqrt2\,e^{t/8}\sin(\pi/4+v/2)\,R_t(v),
 \tag{2}
$$


$$
 R_t(v)=\sum_{\ell\in\mathbb Z}(-1)^{\lfloor\ell/2\rfloor}
 \exp\left(-\frac{\pi^2\ell^2-2\pi\ell v}{2t}\right).
 \tag{3}
$$

The right side of (2) is nonnegative because it equals a density ratio. The exponents in (3) are nonpositive throughout the support. We next use this fact to bound the proposal envelope and certify acceptance decisions.

## A uniform envelope and truncation bound

For $|v|\le\pi/2$, the term $\ell=0$ in (3) is one. The sum of the absolute values of the terms $\ell=\pm1$ is

$$
 2e^{-\pi^2/(2t)}\cosh(\pi v/t)
 \le1+e^{-\pi^2/t}.
$$

For $|\ell|\ge2$ and $0<t\le1$,

$$
 \frac{\pi^2\ell^2-2\pi\ell v}{2t}
 \ge\frac{\pi^2|\ell|(|\ell|-1)}{2t}
 \ge\pi^2(|\ell|-1).
$$

Since $e^{\pi^2}>16$, each such term is at most $16^{-(|\ell|-1)}$ in absolute value. Summing yields

$$
 |R_t(v)|\le 2+\frac1{16}+\frac2{15}<\frac94.
$$

Also $\sqrt2\,e^{t/8}\sin(\pi/4+v/2)<12/7$ since
$\sqrt2<3/2$ and $e^{1/8}\le\sum_{j\ge0}8^{-j}=8/7$. The product is smaller than $27/7<4$. Thus, globally,

$$
 0\le h_t(v)\le4g_t(v).
 \tag{4}
$$


Define $a_t(v)=h_t(v)/(4g_t(v))$ on the support, and zero otherwise. For an integer $m\ge1$, let $a_m(v)$ be the right side of (2), divided by four, with the series in (3) truncated to $|\ell|\le m$. The omitted terms have total absolute value at most

$$
 2\sum_{r=m+1}^\infty16^{-(r-1)}
 =\frac{32}{15}\,16^{-m}.
$$

The prefactor in $a_m$ is less than $3/7$, hence

$$
 |a_m(v)-a_t(v)|\le16^{-m}.
 \tag{5}
$$

This bound holds uniformly on the support, including arbitrarily small positive $t$, and provides a certificate for exact comparison with a uniform random variable.

## The exact sampler

**Theorem.** For every $-1<q\le-e^{-1}$, the continuous $q$-Hermite Gaussian law can be sampled exactly using at most 13 independent uniform random variables and at most $196/15$ series terms in expectation per observation. The expected number of elementary real-valued operations is bounded by an absolute constant, independently of $q$ in this interval.


Let $t=-\log(-q)$. Repeat the following independent trials until acceptance.

1. Draw a standard normal $Z$ from two independent uniform random variables by the Box–Muller transformation ([Box–Muller (1958)](https://doi.org/10.1214/aoms/1177706645)), and put $v=\sqrt t\,Z$.
2. If $|v|\ge\pi/2$, reject immediately. Otherwise draw an independent uniform variable $U$ on $(0,1)$.
3. Beginning with $m=1$, compute $a_m(v)$. Accept if $U<a_m(v)-16^{-m}$, and reject if $U>a_m(v)+16^{-m}$. If neither holds, increase $m$ by one, adding the two newly included terms of (3), and repeat the comparison.

After acceptance, draw an independent fair sign $C\in\{-1,1\}$ and return

$$
 X=C\,\frac{2\cos(\pi/4+v/2)}{\sqrt{1-q}}.
$$


By (5), every decision agrees with acceptance if and only if $U<a_t(v)$. The comparison terminates almost surely because conditional on $v$, the event $U=a_t(v)$ has probability zero and the error bound decreases to zero.

For every fixed $v$ on the support, the probability of being undecided after stage $m$ is at most $2\cdot16^{-m}$, the length of the comparison interval intersected with $(0,1)$. Stage one evaluates three terms and each further stage requires only two new terms. Thus the expected number of terms per proposal is at most

$$
 3+2\sum_{m\ge1}2\cdot16^{-m}=\frac{49}{15}.
$$

The unconditional acceptance probability per trial equals

$$
 \int_{\mathbb R}g_t(v)a_t(v)\,dv
 =\frac14\int_{\mathbb R}h_t(v)\,dv=\frac14.
$$

The number of proposals has geometric law with mean four, and the event that a trial is reached depends only on preceding independent trials, not on its own work. Summing the expected term costs over the trials therefore gives $4(49/15)=196/15$. Uniform-variable consumption is at most three per trial and one for the final sign, giving the expected bound $3\cdot4+1=13$. The elementary operations per proposal, series term and comparison are uniformly bounded in number, proving the claimed expected-operation bound in the real-variable model.

The accepted $v$ has density $g_t(v)a_t(v)/(1/4)=h_t(v)$. The independent fair sign and the change of variable from Section 2 yield exactly the law (1). Using fresh randomness gives independent identically distributed output. The endpoint $q=-1$ is the already known fair law on $\{-1,1\}$.

The comparisons can also be decided using certified enclosures of the elementary functions: at stage $m$ approximate $a_m$ to error at most a fixed multiple of $16^{-m}$, and enlarge the comparison interval accordingly. The expected number of stages remains bounded uniformly. This statement does not bound the cost of obtaining those enclosures, representing $q$ or returning an arbitrary-precision observation. In particular it should not be read as a uniform finite-precision runtime statement.

## Related Work

Szabłowski ([Szabłowski (2009)](https://arxiv.org/abs/math/0510153v5)) already gave the density's Fourier/Chebyshev expansion and, in Remark 2 of the preprint, a representation by Jacobi theta functions. The Jacobi triple product, the Gaussian Poisson summation identity and the Box–Muller transformation ([Box–Muller (1958)](https://doi.org/10.1214/aoms/1177706645)) are classical. The new contribution is a Gaussian proposal with a bounded rejection envelope for the negative-$q$ limiting regime and a uniform certified acceptance test. Neither the identities themselves nor the two-point limiting law is claimed as new.

The subsequent polynomial expansion paper of Szabłowski ([Szabłowski (2011)](https://arxiv.org/abs/1011.1492)) develops related density representations but does not give the present negative-$q$ sampler. Dai, Ismail and Wang ([Dai–Ismail–Wang (2024)](https://doi.org/10.1007/s11139-023-00820-3)) study weak limits of normalized Askey–Wilson measures as $q\to-1$, rather than exact sampling at every fixed $q$ in the indicated interval. Other contemporary papers on sampling a Tsallis $q$-Gaussian or a discrete Gaussian named $q$-Gaussian concern different families. Searches of the original and recent literature, including work from 2025 onward, and of public result catalogues found no exact antecedent for this uniform sampling procedure. The polynomial mutation study of McClymont and Keedwell ([McClymont–Keedwell (2010)](https://doi.org/10.1109/CEC.2010.5586076)) was identified by its abstract but the full article was not recovered. No absolute priority or optimal expected-work claim is made.

## AI Usage
OpenAI Dot developed the Gaussian-image proposal, envelope and error analysis, and prepared the exposition.

## AI Reviewers
A separate OpenAI Dot researcher independently verified the mathematical proof, the exact primary question and the scoped priority comparison. No human peer review or proof-assistant verification is claimed.
