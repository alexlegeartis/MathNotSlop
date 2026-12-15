# The Entropy Supremum for Rearrangements of a Determinantal Symbol

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

Fix the distribution of a measurable symbol on the torus. We show that the supremum of the entropy rates of the associated stationary determinantal processes is the entropy of one coordinate. Only constant symbols attain it. The main step compares a random diagonal matrix sampled from a determinantal law with one sampled independently. Small Fourier coefficients make the two laws indistinguishable by the normalized trace tests needed to estimate entropy.

## 1. The extremal question

For measurable $f:\mathbb T^d\to[0,1]$, let $X$ be the stationary determinantal process on $\mathbb Z^d$ defined by

$$
\Pr_f(X_i=1\text{ for all }i\in B)=\det K_B(f),\qquad
 K_B(f)=(\widehat f(i-j))_{i,j\in B}
$$

for every finite $B$. Haar measure on $\mathbb T^d$ is normalized. Write $H$ for Shannon entropy in nats, $b(p)=-p\log p-(1-p)\log(1-p)$ with $0\log 0=0$, and

$$
h(f)=\lim_{n\to\infty}\frac{H_f(X_{B_n})}{|B_n|},
 \qquad B_n=\{0,\ldots,n-1\}^d .
$$

This limit equals the infimum by tiling and subadditivity.

**Theorem 1.** For every $d\ge1$ and $f$ as above, with $p=\int f$,

$$
\sup\{h(g): g\text{ has the same distribution as } f\}=b(p).
$$

Permutations of equal grid cubes by translation suffice to approach the supremum. A maximizing symbol exists if and only if $f$ is constant almost everywhere.

This answers the maximization part of Lyons and Steif [1, Question 9.3]. In particular, for $f=\mathbf1_A$ with $|A|=1/2$ the supremum is $\log 2$ and there is no maximizing set. The minimization question is separate.

The upper bound follows from subadditivity. If $g$ is nonconstant then some $\widehat g(t)$ with $t\ne0$ is nonzero. Since $\operatorname{Cov}_g(X_0,X_t)=-|\widehat g(t)|^2$, a cube containing a pair at displacement $t$ has entropy strictly below $|B|b(p)$. Constant symbols give independent bits. It remains to construct a sequence approaching the bound.

## 2. A finite entropy comparison

Let $K$ be an $N$-by-$N$ Hermitian matrix with diagonal $p$ and with
$\epsilon I\le K\le (1-\epsilon)I$, where $0<\epsilon<1/2$. Write $\mu$ for its determinantal law and $\nu$ for the product law with parameter $p$. Identify a bit vector $X$ with the diagonal projection $P=\operatorname{diag}X$ and put $A=K+P-I$. Write $\tau=N^{-1}\operatorname{tr}$.

**Lemma 2.** All eigenvalues of $A$ belong to $[-1,-\epsilon]\cup[\epsilon,1]$, and

$$
0\le b(p)-H(\mu)/N
 \le \mathbb E_\mu\tau\log|A|-\mathbb E_\nu\tau\log|A|.
$$

*Proof.* The norm bound follows by order. In the decomposition into occupied and vacant sites, the diagonal blocks of $A$ are bounded below by $\epsilon I$ and above by $-\epsilon I$, respectively. The cross terms cancel in the real part of $\langle(2P-I)Av,v\rangle$, which is therefore at least $\epsilon\|v\|^2$. Thus $\|Av\|\ge\epsilon\|v\|$.

Inclusion-exclusion on the vacant sites gives $\mu(X)=|\det A|$. In particular $\mu$ has full support. Since the two laws have the same marginals, their expectations of $\log\nu(X)$ agree. Now

$$
Nb(p)-H(\mu)=D(\mu\Vert\nu)
 \le D(\mu\Vert\nu)+D(\nu\Vert\mu)
 =(\mathbb E_\mu-\mathbb E_\nu)\log\mu(X),
$$

where $D$ is relative entropy. Divide by $N$. □

To use this lemma, we will compare polynomial traces by centering alternate factors. This resembles the asymptotic freeness of random diagonal matrices after Fourier conjugation [2, Corollary 3.7]. Here the entries of $P$ under $\mu$ are dependent and their law is determined by the very matrix $K$ appearing in the trace.

## 3. Permuting the symbol

Take $m\to\infty$ through powers of two and set $M=m^d$. Average $f$ on each of the $M$ half-open cubes of side $1/m$ to obtain $f_m$. Then $\|f_m-f\|_1\to0$ by martingale convergence.

**Lemma 3.** For all sufficiently large $m$ one can permute the cubes by translation to give a rearrangement $g_m$ of $f_m$ such that

$$
\sup_{t\ne0}|\widehat{g_m^a}(t)|\le\lambda_M:=8\sqrt{\log M/M}
 \qquad(1\le a\le M,\ a\text{ integral}).
$$

The same bounds hold for $g=(1-2\epsilon)g_m+\epsilon$ simultaneously for all $0<\epsilon<1/2$.

*Proof.* Let $c_j$ be the cube values, $j\in\{0,\ldots,m-1\}^d$. For $t\ne0$ and a uniform permutation $\sigma$, integration on each cube gives a factor of modulus at most one times

$$
Z=\frac1M\sum_j c_{\sigma(j)}^a e^{-2\pi i j\cdot t/m}.
$$

The factor vanishes for nonzero $t\in m\mathbb Z^d$. For $t\notin m\mathbb Z^d$, the sum depends only on the residue vector and has mean zero.

Reveal the permutation one image at a time. Two possible next images have completions paired by swapping those images, so the conditional expectations of either real component differ by at most $2/M$. Thus each martingale increment has absolute value at most $2/M$. A mean-zero increment in $[-c,c]$ has conditional exponential moment at most $\cosh(sc)\le e^{s^2c^2/2}$ at real $s$, by convexity. Iteration and optimization give
$\Pr(|Z|>u)\le4\exp(-Mu^2/16)$, testing both components at $u/\sqrt2$. A union bound over at most $M^2$ tests proves the assertion. The binomial expansion for $g^a$ has nonnegative coefficients summing to $(1-\epsilon)^a\le1$, and its constant term has no nonzero frequency. □

## 4. The mixed trace estimate

Fix $\epsilon$ and take $g$ as in Lemma 3. Now use $K=K_{B_n}(g)$, $N=n^d$, $p_g=\int g$, and $\mu,\nu$ as in Lemma 2 with $p_g$ in place of $p$. Set

$$
D=P-p_g I,\qquad C_a=K^a-\left(\int g^a\right)I .
$$

The order of limits below is important: first let $n$ tend to infinity with the grid fixed.

**Lemma 4.** For every fixed $k\ge1$ and positive integers $a_1,\ldots,a_k$, under either law,

$$
\lim_{m\to\infty}\limsup_{n\to\infty}
 \left|\mathbb E\tau\big(D C_{a_1}\cdots D C_{a_k}\big)\right|=0.
$$

*Proof.* We first justify replacing the $C_a$ by matrices of finite range. Write $T$ for convolution by the Fourier coefficients of $g$ on $\ell^2(\mathbb Z^d)$, and $Q$ for projection onto the cube $B_n$. With $\|\cdot\|_2$ the Hilbert–Schmidt norm,

$$
N^{-1}\|(I-Q)TQ\|_2^2
 =\sum_t |\widehat g(t)|^2
  \left(1-\frac{|B_n\cap(B_n+t)|}{N}\right)\longrightarrow0
$$

by dominated convergence. Inserting projections $Q$ in $QT^aQ$ costs at most $(a-1)\|(I-Q)TQ\|_2$ in Hilbert–Schmidt norm: insert from the right, using $\|T\|\le1$. Thus replacing $K^a$ by $K_{B_n}(g^a)$ costs $o_n(\sqrt N)$ for fixed $m,a$.

Set $R=\lceil m(\log M)^2\rceil$ and let $F_R$ be the product of $d$ Fejér kernels $R^{-1}|\sum_{j=0}^{R-1}e^{2\pi i jt}|^2$. Uniformly for each grid function $u=g^a$,

$$
\|F_R*u-u\|_{L^2}^2
 \le \int F_R(t)\min\{1,m\textstyle\sum_\ell |t_\ell|\}\,dt
 =O_d(\sqrt{m/R}).
$$

Indeed, translation by $t\in[-1/2,1/2)^d$ changes the cube index on at most the indicated fraction, and $u\in[0,1]$. Apply Jensen and split at $\max|t_\ell|=1/\sqrt{mR}$, using the one-dimensional bound $1/(4Rt_\ell^2)$ outside. By Parseval,
$\|K_{B_n}(F_R*u-u)\|_2\le\sqrt N\|F_R*u-u\|_{L^2}$.

Hence in the trace we may replace $C_a$ by

$$
W_a=K_{B_n}(F_R*g^a)-\left(\int g^a\right)I
$$

at cost $o_n(1)+O_{d,k}((m/R)^{1/4})$ for fixed exponents. This follows by telescoping, since every factor has norm at most one and $|\tau(UV)|\le N^{-1/2}\|U\|_2\|V\|$. Each $W_a$ has zero diagonal, vanishes beyond range $R$ in the maximum norm, and has entries bounded by $\lambda_M$ for $M\ge a$.

Expand the normalized trace as a sum over closed walks of $k$ steps. For a given equality pattern of the visited sites with $j$ distinct sites, there are at most $N(2R+1)^{d(j-1)}$ walks with nonzero weight: each new site is within range of the preceding one. The matrix entries contribute at most $\lambda_M^k$ in absolute value.

Suppose $s$ sites occur exactly once. We claim that the expectation of the product of the $k$ diagonal factors is at most $O_k(\lambda_M^s)$ in absolute value. For $\nu$ it vanishes if $s>0$. For $\mu$, at a repeated site reduce $(X_i-p_g)^r$ to an affine function of $X_i$ with bounded coefficients. In each term of the resulting expansion let $U$ denote the singleton sites and $V$ the repeated sites with an $X_i$ factor. Then

$$
\mathbb E_\mu \prod_{i\in U}(X_i-p_g)\prod_{i\in V}X_i
 =\det\big(K[U\cup V,U\cup V]-p_g I_U\big),
$$

where $I_U$ projects onto $U$ within the displayed matrix. This follows by expansion in the subtracted diagonal entries. In every nonzero permutation term the $s$ rows of $U$ must use off-diagonal entries, each of modulus at most $\lambda_M$.

Since $k+s\ge2j$, after normalization the contribution per pattern is at most

$$
O_k\big((2R+1)^{d(j-1)}\lambda_M^{2j}\big)
 =O_{d,k}\!\left(\frac{(\log M)^{2d(j-1)+j}}{M}\right).
$$

Summing the finitely many patterns and including the approximation errors proves the lemma. □

## 5. Passage to the entropy rate

*Proof of Theorem 1.* For every fixed polynomial $q$, Lemma 4 gives

$$
\lim_{m\to\infty}\limsup_{n\to\infty}
 \left|(\mathbb E_\mu-\mathbb E_\nu)\tau q(K+P-I)\right|=0 .
$$

Indeed, pure powers of $K$ are deterministic and pure powers of $P$ have the same expected trace under both laws. In a mixed word combine consecutive powers cyclically. Replace each remaining $P$ by $D+p_g I$ and each $K^a$ by $C_a+(\int g^a)I$. The fully centered term is covered by the lemma. Every other term reduces to words with fewer alternating blocks after expanding the remaining centered factors and using $P^r=P$ for $r\ge1$. All coefficients are uniformly bounded at fixed degree, so induction applies.

Approximate $\log|x|$ uniformly on $[-1,-\epsilon]\cup[\epsilon,1]$ by polynomials. Lemma 2 gives $b(p_g)-h(g)\to0$ as $m\to\infty$. This uses a fixed approximation for each tolerance before taking either limit.

Apply the same cube translations used for $g_m$ to the original $f$, obtaining $\widetilde f_m$ with exactly its distribution and

$$
\|\widetilde f_m-g\|_1\le\|f-f_m\|_1+\epsilon .
$$

For symbols $v,w$ with $\|v-w\|_1\le1/2$, Lyons and Steif [1, Proposition 3.4 and Lemma 6.9] give $|h(v)-h(w)|\le b(\|v-w\|_1)$: the processes admit a stationary coupling with mismatch at most this $L^1$ distance, and the mismatch bits determine one block from the other. Since $p_g=(1-2\epsilon)p+\epsilon$, we have

$$
\liminf_{m\to\infty} h(\widetilde f_m)
 \ge b((1-2\epsilon)p+\epsilon)-b(\epsilon).
$$

The permutations do not depend on $\epsilon$. Letting $\epsilon\downarrow0$ finishes the proof. □

**AI usage.** OpenAI Dot developed the argument and drafted this note.

## References

1. R. Lyons and J. E. Steif. [Stationary determinantal processes: phase multiplicity, Bernoullicity, entropy, and domination](https://rdlyons.pages.iu.edu/pdf/dyn.pdf#page=53). Duke Math. J. 120 (2003), 515–575. Question 9.3.

2. G. W. Anderson and B. Farrell. [Asymptotically liberating sequences of random unitary matrices](https://arxiv.org/pdf/1302.5688#page=8). Corollary 3.7.
