# Lacunary Cycle Weights Refute Lugo's Cesàro-Mean Conjecture (2009)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Strictly positive cycle weights with Cesàro mean $\alpha\in(0,1)$ can cause the cycle count of a weighted random permutation to concentrate on one along a subsequence, despite a quantitative rate of mean convergence and absolutely summable weighted perturbations. This refutes Lugo's 2009 conjecture on asymptotic normality, mean and variance. For the same weights, a different subsequence has the predicted Gaussian limit. At the critical spike height, the cycle count divided by $\log n$ has a nondegenerate two-point limiting distribution.

## Original question

For a sequence of positive cycle weights $\sigma=(\sigma_k)_{k\ge1}$, the weight of $\pi\in S_n$ is $w(\pi)=\prod_\gamma \sigma_{|\gamma|}$, with the product over cycles, and its probability is proportional to this weight. Write $K_n$ for its cycle count.

Michael Lugo, [*Profiles of Permutations*](https://doi.org/10.37236/188) (2009), asked whether for nonnegative weights with $\lim_{n\to\infty} n^{-1}\sum_{k\le n}\sigma_k=\alpha$, weighted permutations

> have an asymptotically Gaussian number of cycles as $n\to\infty$, with mean and variance asymptotic to $\alpha\log n$.

This is Conjecture 4.1 of [arXiv v1, p. 18](https://arxiv.org/pdf/0907.5351v1#page=18) and the [journal version, p. 16](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v16i1r99/pdf#page=16), repeated as [Conjecture 4.4.1, p. 105](https://www2.math.upenn.edu/~pemantle/papers/Student-theses/Lugo100407.pdf#page=117) (PDF p. 117) in his 2010 dissertation. The discussion on p. 109 (PDF p. 121) leaves de-Boltzmannization open. There is no upper bound hypothesis; the counterexample has strictly positive weights and does not address the bounded-weight subcase.

## The construction

**Theorem.**
Let $0<\alpha<1$ and $0<\delta<1-\alpha$, and for integers $j\ge 1$ let
$$
 N_j=2^{2^j}, \qquad b_j=N_j^{-\delta}, \qquad
 \sigma_k=\alpha+\sum_{j\ge1}N_j b_j\,\boldsymbol 1_{\{k=N_j\}} .
$$
Use these weights in the probability law above. Then
$$
 \frac1n\sum_{k\le n}\sigma_k=\alpha+O(n^{-\delta}),\qquad
 \sum_{k\ge1}\frac{|\sigma_k-\alpha|}{k}<\infty.
$$
Nonetheless as $j\to\infty$,
$$
 \Pr(K_{N_j}=1)\to1,\quad
 \mathbb E K_{N_j}^{\,p}\to1\quad\text{for every fixed real }p>0,
 \quad \operatorname{Var}(K_{N_j})\to0.
$$
In particular, all three asserted asymptotic properties of C4.1 fail on the same explicit subsequence.

For the very same sequence, at $m_j=N_j^{3/2}$, which is integral and lies strictly between $N_j$ and $N_{j+1}$, one has
$$
 \frac{K_{m_j}-\alpha\log m_j}{\sqrt{\alpha\log m_j}}
 \ \xrightarrow{\ d\ }\ \mathcal{N}(0,1).
$$
Thus the two qualitatively different fixed-size regimes persist in a single explicit weight sequence even though the Boltzmannized regime is logarithmic.


### Proof

The weight mean estimate follows since $N_{j+1}=N_j^2\ge4N_j$ and $1-\delta>0$, so
$$
 \sum_{j:N_j\le n}N_j^{1-\delta}\le
 \frac{n^{1-\delta}}{1-4^{-(1-\delta)}}.
$$
Also $\sum_j b_j=A<\infty$, for instance by $N_{j+1}\ge4N_j$. The exponential cycle-index identity (see [Lugo, Definition 1.1 and Lemma 1.2](https://arxiv.org/pdf/0907.5351v1)), give
$$
 H_n(u)=\frac1{n!}\sum_{\pi\in S_n}w(\pi)u^{K(\pi)}
 =[z^n]\exp\!\left(u\sum_{k\ge1}\frac{\sigma_kz^k}{k}\right)
 =[z^n](1-z)^{-\alpha u}\exp\!\left(u\sum_{i\ge1}b_i z^{N_i}\right).
$$
For $u>0$, the probability generating transform is $H_n(u)/H_n(1)$.
These identities hold formally, or analytically for $|z|<1$ because the weighted perturbation series is absolutely summable on $|z|\le1$.

### Uniform sparse-polynomial coefficient transfer. For fixed compact $I=[u_-,u_+]\subset(0,1/\alpha)$ containing 1, positive $b_i$ with finite sum $A$, and $P_j(z)=\sum_{i\le j} b_i z^{N_i}$, put
$$
 B_j(n,u)=[z^n](1-z)^{-\alpha u}\exp(u P_j(z)).
$$
Suppose $n\to\infty$, $j\to\infty$, and $M=N_j\le n^\eta$ with some fixed $0<\eta<1$. Then uniformly in $u\in I$,
$$
 B_j(n,u)=\frac{\exp(uP_j(1))}{\Gamma(\alpha u)}n^{\alpha u-1}(1+o(1)). \tag{1}
$$

To establish (1), write $a_l(\beta)=[z^l](1-z)^{-\beta}
=\Gamma(l+\beta)/(\Gamma(\beta)\Gamma(l+1))$ for $\beta=\alpha u$ and let $e_{j,r}(u)=[z^r]\exp(uP_j(z))\ge0$. Since $\beta\in(0,1)$, $a_0=1$ and $a_{l+1}/a_l=(l+\beta)/(l+1)<1$, giving $0<a_l\le1$. Uniform Stirling expansion over compact $\beta\subset(0,1)$ gives $a_n(\beta)=n^{\beta-1}/\Gamma(\beta)(1+O(1/n))$.

For $R=\lfloor\sqrt{Mn}\rfloor=o(n)$, the same uniform expansion yields $a_{n-r}(\beta)/a_n(\beta)=1+O(R/n+1/(n-R))$ for $0\le r\le R$. On the other hand,
$$
 \sum_{r>R}e_{j,r}(u)
 \le e^{-R/M}\exp(uP_j(e^{1/M}))
 \le e^{-R/M}\exp(u_+ e A)
$$
because $N_i\le M$ for $i\le j$. This tends to zero faster than any inverse power of n: $R/M\ge \tfrac12n^{(1-\eta)/2}$ for large n. In the convolution
$$
 B_j(n,u)=\sum_{r=0}^n e_{j,r}(u)a_{n-r}(\beta)
$$
the contribution from $r>R$ is therefore $o(a_n(\beta))$ uniformly, using $a_{n-r}\le1$ and a uniform polynomial lower bound for $a_n(\beta)$. On the short range, the preceding ratio estimate yields
$$
 B_j(n,u)/a_n(\beta)=(1+o(1))\sum_{r\le R}e_{j,r}(u)+o(1)
 =\exp(uP_j(1))(1+o(1)).
$$
Since this exponential lies in $[1,e^{u_+A}]$, the multiplicative conclusion (1) holds.

### At a spike. For $n=N_j$ the only contribution from the spike with exponent exactly n in the exponential perturbation is its linear term $u b_j z^{N_j}$ times the constant term 1 of the other factors; later spikes have larger degree. Thus the exact identity is
$$
 H_{N_j}(u)=u b_j+B_{j-1}(N_j,u). \tag{2}
$$
Since $N_{j-1}=N_j^{1/2}$, (1) implies
$$
 B_{j-1}(N_j,u)=\frac{e^{uA}}{\Gamma(\alpha u)}
 N_j^{\alpha u-1}(1+o(1))
$$
uniformly on $I$. At $u=1$, $b_j=N_j^{-\delta}$ and $-\delta>\alpha-1$, hence $B_{j-1}(N_j,1)=o(b_j)$. The weighted mass of n-cycles divided by $n!$ is $\sigma_n/n=\alpha/n+b_j$. Formula (2) gives
$$
 \Pr(K_{N_j}=1)=\frac{\alpha/N_j+b_j}{b_j+B_{j-1}(N_j,1)}\to1.
$$
Choose a fixed $u_0>1$ sufficiently close to 1 that $\alpha u_0<1-\delta$, and choose $I$ containing $u_0$. The same estimate yields $B_{j-1}(N_j,u_0)=o(b_j)$, and hence
$$
 \mathbb E u_0^{K_{N_j}}=H_{N_j}(u_0)/H_{N_j}(1)\to u_0 .
$$
Thus there is a uniform exponential-moment bound. For each fixed real $p>0$, $x^p/u_0^x\to0$ as $x\to\infty$, giving uniform integrability of $K_{N_j}^p$; convergence in probability to 1 yields convergence of all these moments. Apply $p=1,2$ to give the variance limit. Since $\alpha\log N_j\to\infty$, these limits contradict the mean and variance predictions and the Gaussian normalized conclusion.

### Away from spikes. Put $n=m_j=N_j^{3/2}$, so $N_j=n^{2/3}$ and no later spike contributes to degree $n$. Formula (1) now gives $H_n(u)=e^{uA}n^{\alpha u-1}/\Gamma(\alpha u)(1+o(1))$ uniformly for $u$ near 1. Consequently
$$
 \mathbb E u^{K_n}
 =\exp((u-1)(A+\alpha\log n))
 \frac{\Gamma(\alpha)}{\Gamma(\alpha u)}(1+o(1)).
$$
For fixed real $t$ put $u=e^{t/\sqrt{\alpha\log n}}$. Multiplying by $e^{-t\sqrt{\alpha\log n}}$ yields the mgf of the normalized variable, which converges to $e^{t^2/2}$ since the logarithm of the gamma ratio and $A(u-1)$ tend to zero, while $\alpha\log n(u-1)-t\sqrt{\alpha\log n}\to t^2/2$. The standard mgf convergence theorem yields the off-spike Gaussian conclusion. No assertion of a full-sequence CLT is made.

$\square$
## The critical spike height

The identical transfer makes the critical spike scale transparent. For fixed $c>0$, replace $b_j$ by $cN_j^{\alpha-1}$. All weights are positive; their Cesàro mean is $\alpha+O(n^{\alpha-1})$, and $\sum b_j=A_c<\infty$. At $n=N_j$, equation (2) still holds; $b_j$ and $B_{j-1}(n,1)$ now have the same order. Formula (1) implies
$$
 \lambda=\lim_{j\to\infty}\frac{b_j}{b_j+B_{j-1}(N_j,1)}
 =\frac{c}{c+e^{A_c}/\Gamma(\alpha)}\in(0,1).
$$
The probability distribution given by $H_n(u)/H_n(1)$ is a mixture of the constant $K=1$ with probability $b_j/(b_j+B_{j-1}(n,1))$ and the law with pgf $B_{j-1}(n,u)/B_{j-1}(n,1)$. By (1) the latter law, at $u=e^{t/\log n}$, gives the normalized $K/\log n$ mgf tending to $e^{\alpha t}$ for every fixed real t. This proves convergence to constant $\alpha$, also with convergence of every fixed positive moment by the same exponential-uniform-integrability argument. Thus
$$
 K_{N_j}/\log N_j\ \xrightarrow{d}\ \lambda\delta_0+(1-\lambda)\delta_\alpha,
 \qquad
 \frac{\operatorname{Var}(K_{N_j})}{(\log N_j)^2}\to
 \lambda(1-\lambda)\alpha^2.
$$
Here the two delta symbols on the right are point masses, not the earlier spike-decay parameter. The companion is not needed to refute the conjecture.


## Related Work

The exponential generating function and the exact Poisson law of the Boltzmannized cycle count are already present in Lugo ([Lugo, Theorem 4.3](https://arxiv.org/pdf/0907.5351v1#page=19)). In our construction, for $0<x<1$ this count has mean
$$
 \sum_k\sigma_k x^k/k=\alpha\log\frac1{1-x}+\sum_j b_jx^{N_j},
$$
and the last term tends to $A$. Thus this logarithmic mean remains valid before conditioning on size, while the fixed-size count collapses on the spikes. This is the obstruction to de-Boltzmannization.

Betz, Ueltschi and Velenik ([Theorem 2.1, Proposition 2.2](https://doi.org/10.1214/10-AAP697)) use a coefficient convolution of the same form as our transfer estimate. For limiting parameter $\theta<1$, their sufficient hypothesis is the unweighted summability $\sum_k|\sigma_k-\theta|<\infty$; for $\theta\ge1$ it is weighted summability. Our sequence has $\alpha<1$ and violates unweighted summability, despite satisfying the weighted version. The convolution method is credited; the distinction here is the explicit lacunary sizes where a single coefficient overwhelms the logarithmic background.

Nikeghbali and Zeindler ([Definitions 2.8 and 2.11, Theorems 4.2 and 4.4](https://doi.org/10.1214/12-AIHP484)) establish Gaussian and mod-Poisson results under analytic continuation with controlled remainder or pointwise coefficient-decay hypotheses. The lacunary perturbation fails both requirements: its coefficients at $N_j$ are $N_j^{-\delta}$ and its radius-one series has a natural boundary by the Hadamard gap theorem. Maples, Nikeghbali and Zeindler ([2012](https://doi.org/10.1214/ECP.v17-1934)) treat a different log-admissible class. Ercolani and Ueltschi ([2014](https://doi.org/10.1002/rsa.20430)) study regimes of pointwise weight limits and growth. The short-cycle results of Galganov and Ilienko ([2024](https://doi.org/10.1016/j.spl.2024.110169)) use coefficient stability, which also fails here: $H_{N_j-1}(1)$ has the ordinary order $N_j^{\alpha-1}$ by the same transfer estimate with $M=N_{j-1}$, whereas $H_{N_j}(1)\sim b_j$.

Zhao ([§2.1](https://arxiv.org/pdf/1105.1010#page=4)) informally describes product weights satisfying $\sum_k|\zeta_k-1|/k<\infty$ as an asymptotically Ewens subclass. Set $\zeta_k=\sigma_k/\alpha$ in our example. Although this weighted sum is finite, the natural product density relative to the Ewens law of parameter $\alpha$ has expectation (Zhao's equation (3.8))
$$
 \frac{H_{N_j}(1)}{[z^{N_j}](1-z)^{-\alpha}}
 \sim\Gamma(\alpha)N_j^{1-\alpha-\delta}\longrightarrow\infty .
$$
Thus that natural density cannot satisfy the $L^1$ convergence required in Definition 1.1. The formal Theorem 4.2 in ([2012](https://doi.org/10.1214/ECP.v17-1956)) imposes an additional uniform logarithmic condition with a vanishing bound, not met by our spikes. We do not claim that theorem is false.

More recently, Elboim and Gorodetsky ([2024](https://doi.org/10.1007/s11856-024-2609-x)) consider multiplicative arithmetic weights and controlled convergence of means; their discussion of Lugo and Manstavičius does not assert the unrestricted Cesàro claim. The present example concerns the failure of that unrestricted conjecture and makes no assertion about the validity of results with further hypotheses.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the original question, the mathematical arguments, the relevant prior work and the stated scope.
