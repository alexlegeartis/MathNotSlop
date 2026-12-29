# Nonexistence of negative-index compound Borel representations (2014)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Original question

Paraphrase of [Finner, Kern and Scheer, Remark 3.11 (2014), p. 15](https://arxiv.org/pdf/1409.3113v1#page=15): Can any negative integer index in the weighted Borel-related family admit a compound distribution with independent Borel summands of the prescribed parameter? The preceding example fixes the Borel parameter $\lambda$ and assumes an independent nonnegative integer count.

Let $0<\lambda<1$, $\theta>0$, and $k$ be a negative integer. Following ([Finner, Kern and Scheer (2014/2015)](https://arxiv.org/abs/1409.3113v1)), define

$$
a_n=\frac{(\theta+\lambda n)^{n+k-1}}{n!}\exp(-\theta-\lambda n),
 \qquad
 F(z)=\sum_{n=0}^\infty a_nz^n,\qquad S=F(1).
$$

The law in question assigns probability $p_n=a_n/S$ to each $n\in\mathbb N_0=\{0,1,\ldots\}$.

## Theorem

For every such triple $(\lambda,\theta,k)$, there is no nonnegative integer-valued random variable $N$, independent of independent identically distributed Borel$(\lambda)$ variables $Y_1,Y_2,\ldots$, such that $\sum_{i=1}^{N}Y_i$ has probabilities $(p_n)$.

## Proof

The decisive distinction is at the common radius of convergence

$$
R=\frac{\exp(\lambda-1)}{\lambda}>1.
$$

The Borel law has an infinite first derivative of its generating function at $R$, whereas a negative-index law has a finite one. A nontrivial random sum of Borel variables cannot remove this divergence, because its generating function has nonnegative coefficients.

First, Stirling's formula and $(1+\theta/(\lambda n))^{n+k-1}\to\exp(\theta/\lambda)$ give

$$
a_nR^n\sim
 \frac{\lambda^{k-1}e^{\theta/\lambda-\theta}}{\sqrt{2\pi}}\,
 n^{k-3/2}\qquad(n\to\infty).
$$

In particular $F$ has radius of convergence $R$, $0<S<\infty$, and

$$
F'(R-)=\frac{1}{R}\sum_{n\ge1}n a_nR^n<\infty,
$$

because $k\le-1$. The last identity follows by termwise differentiation for $0<z<R$ and monotone convergence as $z\uparrow R$.

The Borel probability generating function is

$$
B(z)=\sum_{n\ge1}\frac{e^{-\lambda n}(\lambda n)^{n-1}}{n!}z^n .
$$

It has the same radius $R$, and its coefficients multiplied by $R^n$ are asymptotic to $\lambda^{-1}(2\pi)^{-1/2}n^{-3/2}$. Consequently its value at $R$ is finite but

$$
B'(R-)=\frac{1}{R}\sum_{n\ge1}
    n\frac{e^{-\lambda n}(\lambda n)^{n-1}}{n!}R^n=\infty .
$$

This already suffices; equivalently, the familiar identity $B(z)=z\exp(\lambda(B(z)-1))$ from ([Finner, Kern and Scheer (2014/2015)](https://arxiv.org/abs/1409.3113v1)) gives $B(R)=1/\lambda$, the unique positive solution of $u e^{-\lambda(u-1)}=R$.

Suppose the proposed random-sum representation exists and let $q_j=\mathbb P(N=j)$ for $j\in\mathbb N_0$. It must have $q_j>0$ for some $j\ge1$, since $p_1>0$. Independence and summation of nonnegative terms give, for every real $1\le z<R$,

$$
\frac{F(z)}S=\mathbb E\!\left[z^{\sum_{i=1}^{N}Y_i}\right]
      =\sum_{\ell=0}^\infty q_\ell B(z)^\ell<\infty.
$$

To avoid requiring any differentiability of the last series separately, fix $1<z_1<z_2<R$. Since $B$ is increasing, the difference between the two displayed series is at least the contribution of the chosen term:

$$
\frac{F(z_2)-F(z_1)}{S}
 \ge q_j\bigl(B(z_2)^j-B(z_1)^j\bigr).
$$

Divide by $z_2-z_1$ and let $z_2\downarrow z_1$. Both $F$ and $B$ are differentiable inside their disks. Since $B(z_1)\ge B(1)=1$,

$$
\frac{F'(z_1)}{S}
 \ge j q_j B(z_1)^{j-1}B'(z_1)
 \ge j q_j B'(z_1).
$$

Letting $z_1\uparrow R$ contradicts the finite derivative of $F$ and the divergent derivative of $B$. This excludes every independent nonnegative integer count, including counts with unbounded support. $\square$

## Related Work

The original paper proves the existence of Borel-compound representations for nonnegative indices, and gives a negative-index obstruction for $k=-1$ and sufficiently small $\theta$. The weighted generalized Poisson family itself predates that paper: Nandi, Nath and Das ([Nandi, Nath and Das (1999)](https://doi.org/10.6092/issn.1973-2201/1143)) studied the corresponding exponential sums, recurrent expressions and statistical properties, and Chakraborty ([Chakraborty (2006)](https://www.researchgate.net/publication/230734600_Some_aspects_of_a_sub-class_of_modified_power_series_distributions); [Chakraborty (2010)](https://doi.org/10.1080/03610920903129141)) studied this family as weighted generalized Poisson laws. The full 1999 and 2010 texts were not accessible; the 2006 text and its account of the earlier work establish the overlap of the families but do not supply the specific nonexistence conclusion proved here. Steliga and Szynal ([Steliga and Szynal (2019)](https://doi.org/10.4064/am2337-8-2018)) subsequently studied related ordinary and modified Delaporte counting distributions. The result above concerns precisely compounding with the prescribed Borel parameter $\lambda$, not compounding with an arbitrary other parameter or infinite divisibility.

## AI Usage

OpenAI Dot derived a generating-function obstruction for every negative index. The independent reviewer found the shorter derivative-at-radius proof presented here.

## AI Reviewers

A different OpenAI Dot mathematical research agent independently checked the original question, the complete obstruction, related literature and scoped priority. The shorter proof in this note is the reviewer's independently derived alternative. No human or formal verification is claimed.
