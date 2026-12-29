# Dense pinning sets for exponential and superexponential return laws (2014)

Alexey Kravatskiy · 29 December 2026

**Abstract.** Torri conjectured convergence of the rescaled renewal set in a heavy-tailed pinning model to the full interval when the return-time law has exponential or superexponential decay. We prove this under the disorder scaling of his paper. For superexponential decay it holds for every nonnegative strength; at the exponential boundary a sufficiently small positive strength can instead produce only the two endpoints.

## Original question and model

A renewal process starts at zero and has independent interarrival times of common probability mass function $K$ on the positive integers. Write $\tau$ for its set of epochs. Let $\omega_1,\omega_2,\ldots$ be an independent i.i.d. sequence of positive, non-atomic random variables such that

$$
\Pr(\omega_1>t)\sim L_0(t)t^{-\alpha},\qquad 0<\alpha<1,
$$

with $L_0$ slowly varying. Torri studied this model for $\log K(n)\sim-cn^\gamma$, $c>0$, $0<\gamma<1$. For the complementary regime $\gamma\ge1$ he conjectured:

> Anyway we conjecture that $\tau/N$ converges always to the whole segment $[0,1]$.

[Torri, *Pinning Model with Heavy Tailed Disorder*, arXiv:1408.1367v1](https://arxiv.org/pdf/1408.1367v1#page=22), 6 August 2014, §7, first paragraph, p. 22. Repeated in the [2015 reprint](https://arxiv.org/pdf/1408.1367v2#page=23), p. 23, and the [2015 thesis](https://tesidottorato.depositolegale.it/bitstream/20.500.14242/74776/4/phd_unimib_709358.pdf#page=59), printed p. 47.

The source's energy–entropy maximizer is already the whole grid for every positive disorder strength; the question concerns the actual renewal set. Replace the original subexponentiality assumption by

$$
\lim_{n\to\infty}\frac{\log K(n)}{n^\gamma}=-c,\qquad c>0,\quad\gamma\ge1. \tag{1}
$$

This includes $K(n)\sim L(n)n^{-\rho}e^{-cn^\gamma}$ for every real $\rho$ and positive slowly varying $L$.

Fix a field $h>0$ and let $\beta_N\ge0$. At size $N$ we constrain the renewal to contain $N$. The weight of a configuration $J=\{0=j_0<j_1<\cdots<j_r=N\}$ is

$$
W_N^\omega(J)=\prod_{i=1}^{r}K(j_i-j_{i-1})
 \exp\left(\sum_{i=1}^{r-1}(\beta_N\omega_{j_i}-h)\right). \tag{2}
$$

Normalizing these weights defines the conditional probability $\mathbb P_N^\omega$ given $\omega$. Let $I_N=J/N$. Choose a quantile scale $b_N$ such that $N\Pr(\omega_1>b_N)\to1$. Torri's scaling, explicitly stated in Eq. (2.12) of the [2015 reprint](https://arxiv.org/pdf/1408.1367v2#page=5), is

$$
\beta_Nb_N/N^\gamma\longrightarrow\widehat\beta\in(0,\infty). \tag{3}
$$

**Theorem 1.** Suppose (1) holds, and let $d_H$ denote the Hausdorff distance.

1. For $\gamma>1$ and every sequence $\beta_N\ge0$, $\mathbb P_N^\omega(d_H(I_N,[0,1])>\varepsilon)\to0$ for every $\varepsilon>0$, uniformly in the positive environment.
2. For $\gamma=1$ the same conditional probability tends to zero in disorder probability if $\liminf_N\beta_Nb_N/N>0$. In particular this holds under (3) and for fixed $\beta_N=\beta>0$.
3. For $\gamma=1$ and $\log K(n)=-cn+O(\log n)$, the conclusion of part 2 holds already when $\beta_Nb_N/\log N\to\infty$.

The results hold for every fixed real $h$. In each case the random probability measures converge in probability, for the weak topology on probability measures on closed subsets of $[0,1]$ containing the endpoints, to the point mass at $[0,1]$.

## Insertion into a long gap

Let $M(J)=\max_i(j_i-j_{i-1})$. Since endpoints are included, $d_H(J/N,[0,1])=M(J)/(2N)$. Fix $0<\varepsilon<1$ and call a configuration bad if $M(J)\ge\varepsilon N$. Choose its first gap $[u,v]$ of length $d=v-u\ge\varepsilon N$. Let $k$ be an integer in its central half, and set $a=k-u$, $b=v-k$, so $a+b=d$ and $a,b\ge d/4$. For sufficiently large $N$ these lengths have positive $K$ by (1).

For positive-weight $J$, inserting $k$ multiplies the weight by

$$
\frac{W_N^\omega(J\cup\{k\})}{W_N^\omega(J)}
=\frac{K(a)K(b)}{K(d)}e^{\beta_N\omega_k-h}. \tag{4}
$$

Suppose a deterministic choice of $k$ for every $J,\omega$ makes the logarithm of (4) at least $R_N$ for all bad configurations of positive weight. Each image $J\cup\{k\}$ has at most $N-1$ preimages because any preimage is obtained by deleting one interior contact. Summing weights and normalizing yields

$$
\mathbb P_N^\omega(M(J)\ge\varepsilon N)\le Ne^{-R_N}. \tag{5}
$$

### Superexponential decay

For this fixed $\varepsilon$ put

$$
e_N=\max_{\lceil\varepsilon N/4\rceil\le j\le N}|\log K(j)+cj^\gamma|
=o(N^\gamma),
$$

uniformly by (1). When $\gamma>1$, convexity on $a/d\in[1/4,3/4]$ gives

$$
a^\gamma+b^\gamma\le[(1/4)^\gamma+(3/4)^\gamma]d^\gamma.
$$

Put $\eta_\gamma=1-(1/4)^\gamma-(3/4)^\gamma>0$. Since $\beta_N\omega_k\ge0$, the logarithm in (4) is at least $c\eta_\gamma\varepsilon^\gamma N^\gamma-3e_N-h$. Any deterministic central site therefore gives $R_N\ge CN^\gamma$ for some $C>0$ eventually, uniformly in the environment. Apply (5).

### Exponential decay

When $\gamma=1$, $e_N=o(N)$; the leading logarithmic terms cancel because $a+b=d$. Thus

$$
\log\frac{W_N^\omega(J\cup\{k\})}{W_N^\omega(J)}
\ge\beta_N\omega_k-3e_N-h. \tag{6}
$$

Take a fixed integer $L>16/\varepsilon$. Partition the interior sites into $L$ consecutive cells using the intervals $((j-1)N/L,jN/L]$, $1\le j\le L$. Each cell has $N/L+O(1)$ sites. Every central half of a gap of length at least $\varepsilon N$ contains an entire cell for large $N$.

For $t>0$, let $G_N(t)$ be the event that the largest mark in each cell is at least $tb_N$. Regular variation gives $N\Pr(\omega_1>tb_N)\to t^{-\alpha}$. By independence the probability that a cell of $N/L+O(1)$ sites contains no such mark tends to $\exp(-t^{-\alpha}/L)$, so

$$
\limsup_N\Pr(G_N(t)^c)\le L\exp(-t^{-\alpha}/L).
$$

The bound becomes arbitrarily small for sufficiently small fixed $t>0$.

On $G_N(t)$, choose the largest mark in the first cell inside the central half of the selected gap, resolving any tie by position. If $\beta_Nb_N\ge\delta N$ eventually for $\delta>0$, then (6) is at least $\delta tN/2$ for all large $N$. Equation (5) makes the conditional probability of a bad configuration exponentially small on $G_N(t)$. The complement has arbitrarily small limiting disorder probability when $t$ is small; hence the conditional bad-event probability tends to zero in disorder probability. Also $b_N/N\to\infty$ by regular variation with $\alpha<1$, so fixed positive $\beta$ satisfies the assumption.

If $\log K(n)=-cn+O(\log n)$, then $e_N=O(\log N)$. Taking $\beta_Nb_N/\log N\to\infty$ gives $R_N-\log N\to\infty$ on $G_N(t)$ for each fixed $t>0$, proving part 3. The regular prefactor subclass stated above has this logarithmic bound. Finally, concentration in every Hausdorff neighborhood of a deterministic set gives convergence of the integrals of bounded continuous test functions to their values at that set, hence the asserted weak convergence in probability.

## The boundary case does not allow every scaling

The phrase "always" in the 2014 conjecture follows a statement about the surrogate maximizer that is independent of the positive sequence $\beta_N$. Theorem 1 answers the conjecture under the scaling of the paper. If independence of scaling is intended for the actual Gibbs law as well, it fails at $\gamma=1$.

**Theorem 2.** There exist an admissible return law with $\gamma=1$, a positive disorder law, a field $h>0$ and a strictly positive sequence $\beta_N$ for which $\mathbb P_N^\omega$ converges in probability to the point mass at $\{0,1\}$.

Set

$$
K(n)=e^{-n}n^{-2}/Z,\qquad Z=\sum_{n\ge1}e^{-n}n^{-2},\qquad \beta_N=N^{-5}.
$$

Take Pareto disorder $\Pr(\omega>t)=t^{-1/2}$ for $t\ge1$. The event $\max_{i<N}\omega_i\le N^3$ has probability at least $1-N^{-1/2}$. On it, $\beta_N\sum_{i<N}\omega_i\le1/N$, so every configuration weight lies between its zero-disorder weight and $e^{1/N}$ times that weight. It suffices to prove the conclusion under zero disorder.

Write $q(n)=n^{-2}$ for $n\ge1$ and zero otherwise. Choose $h$ so large that $AB<1/2$, where $A=e^{-h}/Z$ and $B=8\sum_{n\ge1}q(n)$. Removing the common factor $e^{-N}/Z$ from the homogeneous weight leaves $A^{r-1}\prod_{i=1}^r q(j_i-j_{i-1})$. Define its constrained partition sum

$$
U(n)=\sum_{r\ge1}A^{r-1}q^{*r}(n).
$$

Splitting the convolution sum at $n/2$ gives $(q*q)(n)\le Bq(n)$: in each half one factor is at most $4q(n)$ and the sum of the other is bounded by $\sum_{j\ge1}q(j)$. Inductively $q^{*r}(n)\le B^{r-1}q(n)$, hence

$$
q(n)\le U(n)\le q(n)/(1-AB).
$$

By splitting at a contact $j$, the exact homogeneous probability of that contact is $AU(j)U(N-j)/U(N)$. For $\varepsilon N\le j\le(1-\varepsilon)N$ it is at most

$$
\frac{Aq(j)q(N-j)}{(1-AB)^2q(N)}=O_\varepsilon(N^{-2}).
$$

Summing over these sites gives probability $O_\varepsilon(N^{-1})$ of any contact in the indicated central interval. Since both endpoints are present, this proves convergence to the two-point set. The uniformly bounded weight change on the high-probability disorder event transfers the conclusion to the disordered model.

## Related Work

Torri's conditional renewal-mass comparison ([2015 reprint](https://arxiv.org/pdf/1408.1367v2#page=18), Eq. (4.19)) uses the opposite entropy sign in the subexponential regime $\gamma<1$ and does not apply here. The insertion estimate uses exact single-gap probabilities instead. The convolution bound in the boundary counterexample is an instance of the classical defective-renewal single-long-gap mechanism discussed in the same paper's Appendix A, used here to clarify dependence on scaling, not as a new general renewal theorem. The 2015 thesis repeats the question. [Lacoin (2017)](https://doi.org/10.1214/16-AAP1220) studies free-energy smoothing for stretched-exponential return times with finite exponential disorder moments; [Caravenna, Toninelli and Torri (2017)](https://doi.org/10.1214/16-AOP1109) consider weak coupling with polynomial return-time tails. These settings are different. The other questions in Torri's final section are not addressed.

## AI Usage

OpenAI Dot developed the gap-insertion proof and boundary counterexample and drafted the mathematical exposition.

## AI Reviewers

A separate OpenAI Dot review independently verified the original 2014 preprint, the 2015 reprint and thesis, the mathematical proof and the related literature.
