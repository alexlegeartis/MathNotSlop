# Fourier-Transformable Measures Outside the Span of Positive-Definite Measures (2016)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

The complex linear span of positive-definite Radon measures is strictly smaller than the space of Fourier-transformable Radon measures, even on the compactly generated, second-countable group $G=\mathbb T\times\mathbb Z$. We construct a measure whose Fourier transform has two nearly cancelling atoms in each integer fibre. A positive majorant that is the Fourier transform of a Radon measure would have uniformly bounded fibre masses and commuting iterated limits of its fibre measures. A prescribed ordering of integer indices forces the common limit to contain arbitrarily many distinct unit atoms, a contradiction. This answers the algebraic-span question of Richard and Strungaru (2016) and its later formulations.

## Original question and theorem

Richard and Strungaru ([Richard–Strungaru 2016, Remark C.11(ii), p. 23 of v1](https://arxiv.org/pdf/1606.08831v1#page=23)) posed the problem in the 2016 preprint:

> It is an open question whether any such $\mu$ is a linear combination of positive definite measures.

Here $\mu$ is Fourier transformable. The question is restated in [Remark C.11(iii), pp. 23–24 in v2](https://arxiv.org/pdf/1606.08831v2#page=23). The question arises in the compactly generated locally compact abelian setting of Appendix C.1. Strungaru ([Strungaru 2019, Conjecture 8.1](https://arxiv.org/pdf/1807.03815v2#page=21)) subsequently formulated the same equality for second-countable locally compact abelian groups; Spindeler and Strungaru ([Spindeler–Strungaru 2021, p. 24](https://arxiv.org/pdf/2111.03304#page=24)) recorded it as open in 2021.

For a locally compact abelian group $G$, put $K_2(G)=\operatorname{span}\{f*h:f,h\in C_c(G)\}$. A Radon measure $\mu$ is Fourier transformable if a Radon measure $\nu$ on the dual group exists such that $\check h\in L^1(|\nu|)$ and $\mu(h)=\nu(\check h)$ for all $h\in K_2(G)$. A Radon measure $\lambda$ is positive definite if $\lambda(f*\widetilde f)\ge0$ for every $f\in C_c(G)$, where $\widetilde f(x)=\overline{f(-x)}$. The measure version of Bochner's theorem says that positive-definite Radon measures are Fourier transformable with positive transforms ([Richard–Strungaru 2016, Theorem C.10](https://arxiv.org/pdf/1606.08831v1#page=23)). Thus one inclusion in the proposed equality is classical.

**Theorem.** There is a Fourier-transformable complex Radon measure on $\mathbb T\times\mathbb Z$ that is not a finite complex linear combination of positive-definite Radon measures.

Write $\mathbb T=\mathbb R/\mathbb Z$ with normalized Haar measure and equip $\mathbb Z$ with counting measure. The dual group is $\mathbb Z\times\mathbb T$, and our inverse Fourier convention is
$$
 \check h(n,t)=\sum_{j\in\mathbb Z}\int_{\mathbb T}h(x,j)e^{2\pi i(nx+jt)}\,dx.
$$
In particular, $\check{(f*h)}=\check f\,\check h$.

## A signed measure with prescribed atoms

For each $k\ge2$, $1\le r\le k$ and $i\ge1$, set
$$
 E_{k,r,i}=2^k3^r5^i,\qquad N_{k,r,i}=2^{E_{k,r,i}}.
$$
All sums $S_k(i_1,\ldots,i_k)=\sum_{r=1}^k N_{k,r,i_r}$ are distinct across different tuples and different $k$: their binary expansions identify every triple.

For each $k$, choose $k!$ distinct points $t_{k,\pi}\in\mathbb T$, indexed by permutations $\pi$ of $\{1,\ldots,k\}$. Define $t_n=t_{k,\pi}$ if $n=S_k(i_1,\ldots,i_k)$ with
$i_{\pi(1)}<\cdots<i_{\pi(k)}$, and $t_n=0$ otherwise. Set $\epsilon_n=2^{-|n|-3}$ and
$$
 \nu=\sum_{n\in\mathbb Z}\delta_n\otimes
       (\delta_{t_n}-\delta_{t_n+\epsilon_n}).
$$
This is a Radon measure on $\mathbb Z\times\mathbb T$. Each fibre has variation exactly $2$, and the positive measure $|\nu|$ contains $\delta_n\otimes\delta_{t_n}$ for every $n$. The shifts are summable and nonzero modulo $1$.

## An explicit inverse Radon measure

For $j\in\mathbb Z$ define
$$
 g_j(x)=\sum_{n\in\mathbb Z} e^{2\pi i n x}
 \big(e^{2\pi ijt_n}-e^{2\pi ij(t_n+\epsilon_n)}\big).
$$
The coefficient in parentheses has modulus at most $2\pi |j|\epsilon_n$, so this is an absolutely and uniformly convergent series for every fixed $j$. Hence the prescription $\mu(dx,\{j\})=g_j(x)\,dx$ defines a complex Radon measure on $\mathbb T\times\mathbb Z$.

We verify Fourier transformability in the measure sense, including the integrability requirement. If $f\in C_c(G)$ vanishes outside fibres indexed by a finite set $J$, then
$$
 |\check f(n,t)|^2\le |J|\sum_{j\in J}
 \left|\int_{\mathbb T}f(x,j)e^{2\pi i n x}\,dx\right|^2.
$$
By Parseval and the fibre variation bound,
$$
 \int|\check f|^2\,d|\nu|
 \le 2|J|\sum_{j\in J}\|f(\cdot,j)\|_2^2<\infty.
$$
The convolution identity and Cauchy–Schwarz now give $\check h\in L^1(|\nu|)$ for every $h\in K_2(G)$.

Uniform absolute convergence of the series for $g_j$, together with the finite set of nonzero fibres of $h$, permits termwise integration and rearrangement:
$$
\begin{aligned}
 \mu(h)&=\sum_{j,n}\left(\int_{\mathbb T}h(x,j)e^{2\pi i n x}\,dx\right)
       \big(e^{2\pi ijt_n}-e^{2\pi ij(t_n+\epsilon_n)}\big)\\
 &=\sum_n\big(\check h(n,t_n)-\check h(n,t_n+\epsilon_n)\big)
 =\nu(\check h).
\end{aligned}
$$
The double sum converges absolutely by summability of $\epsilon_n$ and finite $j$ support; the last integral exists absolutely by the preceding $L^1$ estimate. Thus $\widehat\mu=\nu$.

## The majorant obstruction

Suppose $\mu=\sum_{\ell=1}^M c_\ell\lambda_\ell$, with each $\lambda_\ell$ positive definite and $c_\ell\in\mathbb C$. The classical measure Bochner theorem and uniqueness of the Fourier transform imply that
$$
 \sigma=\sum_{\ell=1}^M|c_\ell|\widehat\lambda_\ell
 =\widehat\lambda,\qquad
 \lambda=\sum_{\ell=1}^M |c_\ell|\lambda_\ell
$$
is a positive measure satisfying $\sigma\ge|\nu|$. Write $\sigma_n=\sigma(\{n\}\times\cdot)$ and $\lambda_m=\lambda(\cdot\times\{m\})$. In particular, $\sigma_n\ge\delta_{t_n}$.

For integers $n,m$, the test function $\psi_{n,m}(x,j)=e^{-2\pi i n x}\mathbf1_{\{j=m\}}$ belongs to $K_2(G)$ since $\psi_{n,m}*\psi_{n,0}=\psi_{n,m}$. Its inverse Fourier transform is $\mathbf1_{\{n'=n\}}e^{2\pi imt}$ at $(n',t)$. Consequently
$$
 a_m(n):=\int_{\mathbb T}e^{2\pi imt}\,d\sigma_n(t)
 =\int_{\mathbb T}e^{-2\pi i n x}\,d\lambda_m(x).
 \tag{1}
$$
Here each $\lambda_m$ is a finite complex measure on the compact torus. Taking $m=0$ in (1) shows
$$
 0\le \sigma_n(\mathbb T)\le |\lambda_0|(\mathbb T)=:C<\infty,
$$
uniformly in $n$.

## Commuting limits of the fibre measures

Fix $k\ge2$. For each $r$ the sequence of characters $e^{-2\pi iN_{k,r,i}x}$ is bounded by $1$ in every $L^\infty(|\lambda_m|)$. The predual $L^1(|\lambda_m|)$ is separable, so its unit dual ball is weak-* compact and metrizable. Diagonal subsequence selection over the countable set of integers $m$ gives increasing indices $i_r(l)$ such that
$$
 e^{-2\pi iN_{k,r,i_r(l)}x}\ \longrightarrow\ u_{r,m}(x)
 \quad\text{weak-* in }L^\infty(|\lambda_m|),\qquad \|u_{r,m}\|_\infty\le1
$$
for every $m$. Zero fibre measures need no extraction. Choose these subsequences independently for each $r$.

Abbreviate $n(l_1,\ldots,l_k)=S_k(i_1(l_1),\ldots,i_k(l_k))$. By (1),
$$
 a_m(n(l_1,\ldots,l_k))=
 \int_{\mathbb T}\prod_{r=1}^k e^{-2\pi iN_{k,r,i_r(l_r)}x}\,d\lambda_m(x).
$$
Take the $k$ successive limits $l_r\to\infty$ in any order. At each step all not-yet-varied characters and all previously obtained weak-* limits are bounded measurable factors. Their product with the polar density of $\lambda_m$ relative to $|\lambda_m|$ belongs to $L^1(|\lambda_m|)$. The defining weak-* convergence therefore gives the limit
$$
 A_m=\int_{\mathbb T}\prod_{r=1}^k u_{r,m}(x)\,d\lambda_m(x)
$$
for every order, independent of that order.

The positive measures $\sigma_{n(l_1,\ldots,l_k)}$ have masses at most $C$. At every intermediate limit, all their Fourier moments converge by the same argument. Compactness of the bounded positive measure ball on $\mathbb T$ and density of trigonometric polynomials in $C(\mathbb T)$ imply weak convergence of the measures themselves at every step. Indeed any two subsequential limits agree on every character and have identical integrals against all continuous functions. At the end we obtain a positive measure $\tau_k$ of mass at most $C$, with Fourier moments $A_m$. Thus the final measure $\tau_k$ is the same in all $k!$ iterated-limit orders.

## Forcing all prescribed atoms

Fix a permutation $\pi$. Send $l_{\pi(k)}$ to infinity first, then $l_{\pi(k-1)}$, and continue in decreasing position order. Whenever the remaining fixed indices are strictly ordered according to $\pi$, the first varied index $i_{\pi(k)}(l_{\pi(k)})$ eventually exceeds every fixed index. The definition of $t_n$ then guarantees that the corresponding fibre measure dominates $\delta_{t_{k,\pi}}$. Domination passes to the limit because the positive cone of finite measures on the torus is weakly closed.

Inductively, after any number of inner limits the resulting measure dominates the same unit atom whenever the remaining fixed indices are strictly ordered according to $\pi$. Indeed the next varied index eventually exceeds all the still-fixed indices, allowing the induction hypothesis to be applied on a tail; weak closure preserves the resulting inequality. After the last limit no fixed-index condition remains. We conclude that
$$
 \tau_k\ge \delta_{t_{k,\pi}}.
$$
The same $\tau_k$ arises for every permutation. Since the $k!$ prescribed points are distinct, it follows that $\tau_k(\mathbb T)\ge k!$. This contradicts the uniform bound $C$ for sufficiently large $k$, completing the proof.

## Related Work

Richard and Strungaru ([Richard–Strungaru 2016](https://arxiv.org/pdf/1606.08831v1#page=23)) and Strungaru ([Strungaru 2019](https://arxiv.org/pdf/1807.03815v2#page=21)) relate the algebraic-span question to Argabright and Gil de Lamadrid ([Argabright–Gil de Lamadrid 1974, p. 29](https://doi.org/10.1090/memo/0145)). Torres de Squire ([Torres de Squire 1987, Section 4, Theorem 4.3 and Remark 4.4](https://doi.org/10.1155/S0161171287000541)) established density of the span of positive-definite measures in the Fourier-transformable measures for the weak-* topology induced by $C_c(G)$. Such density is consistent with the strict algebraic inclusion proved here; the historical 1974 discussion should not be identified unconditionally with the later explicit algebraic formulation.

Strungaru's Proposition 8.2 and Theorem 8.5 ([Strungaru 2019](https://arxiv.org/pdf/1807.03815v2#page=21)) give positive decomposition results for lattice and Meyer support. His subsequent work ([Strungaru 2023](https://doi.org/10.4153/S0008439523000164)) concerns lifting measures with weak Meyer support in cut-and-project schemes. Spindeler and Strungaru ([Spindeler–Strungaru 2021, Proposition 7.8 and Corollary 7.9](https://arxiv.org/pdf/2111.03304#page=24)) obtain the algebraic span result in the enlarged setting of positive-definite semi-measures, which need not extend to Radon measures. Their work on continuity ([Spindeler–Strungaru 2021](https://doi.org/10.1016/j.jmaa.2021.125062)) and on distributional Eberlein decomposition ([Spindeler–Strungaru 2024](https://doi.org/10.1002/mana.202100658)) concerns distinct questions.

The measure version of Bochner's theorem and the corresponding positivity equivalence are classical; Feichtinger et al. ([Feichtinger et al. 2026, Remark 8.5 and Corollary 8.7](https://arxiv.org/abs/2411.14987v2)) also clarify that Fourier-transformability in the Argabright–Gil de Lamadrid sense does not require the original measure to be translation bounded. The proof here uses that measure definition and derives the needed uniform bound for the positive dual majorant directly from (1). We make no claim specific to Euclidean groups, positive original measures, or twice-transformable measures.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the exact original question, the mathematical arguments, the relevant prior work and the stated scope.
