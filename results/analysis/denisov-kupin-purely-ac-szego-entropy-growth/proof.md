# Nearly Square-Root Entropy for an Absolutely Continuous Szegő Measure (2011)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For every positive sequence $h(N)\to0$, a single purely absolutely continuous Szegő probability measure on the unit circle has polynomial entropy at least $h(N)\sqrt N$ along an infinite subsequence. The density can be conjugation-symmetric and arbitrarily close to the uniform density, with arbitrarily small logarithmic deficit. This resolves the conjecture of Denisov and Kupin (2011). Their finite entropy construction is combined with a total-variation estimate for Bernstein–Szegő approximants, allowing the successive entropy witnesses to persist in an absolutely continuous limit. The same construction gives large entropy integrals on the corresponding real interval and refutes the characterization of Szegő weights proposed in the 2006 addendum to Question 5.5 of *Open problems in constructive function theory*.

## Original question and result

Let $m$ be normalized arclength on $\mathbb T=\{z:|z|=1\}$. For a probability $\mu$ on $\mathbb T$ with infinite support, write $\varphi_N$ for its degree-$N$ orthonormal polynomial with positive leading coefficient, and set
$$
  \varepsilon_N(\mu)=\int_{\mathbb T}|\varphi_N|^2\log|\varphi_N|\,d\mu .
$$
The integrand is zero at zeros of the polynomial. A Szegő measure is a probability whose absolutely continuous part $w\,dm$ satisfies $\int\log w\,dm>-\infty$; a singular part is allowed. Denisov and Kupin [Denisov and Kupin (2013)](https://people.math.wisc.edu/~denissov/entropy4.pdf) showed that for each fixed Szegő measure $\varepsilon_N=o(\sqrt N)$, and that no prescribed smaller rate bounds the entropy along all degrees of every fixed Szegő measure. Their construction allowed a singular part. They asked:

> We conjecture that the construction from theorem 1.1 can be adjusted to produce an a.c. measure $\sigma$.
>
> [Denisov and Kupin (2011), p. 2.](https://arxiv.org/pdf/1112.5478v1#page=2)

The same conjecture occurs on p. 2 of the [revised author manuscript](https://people.math.wisc.edu/~denissov/entropy4.pdf#page=2). Their Remark 2.4 already gives sharp finite-degree suprema using absolutely continuous approximants. The issue is instead to find one absolutely continuous measure that works for infinitely many degrees.

**Theorem.**
For every positive $h:\mathbb N\to(0,\infty)$ with $h(N)\to0$, and any $\eta,\delta>0$, there exist a conjugation-symmetric probability density $w>0$ almost everywhere on $\mathbb T$ and strictly increasing even integers $N_k=2n_k$ such that
$$
 \log w\in L^1(m),\qquad \|w-1\|_1<\eta,\qquad
 -\int\log w\,dm<\delta ,
$$
and
$$
 \varepsilon_{N_k}(w\,dm)\ge h(N_k)\sqrt{N_k}.
 \tag{1}
$$
Let $W(x)\,dx$ be the image of $w\,dm$ under $x=\cos\theta$ and $p_n$ its orthonormal polynomials. For the same indices,
$$
 \int_{-1}^1|p_{n_k}|^2\log|p_{n_k}|\,W\,dx
 \ge h(n_k)\sqrt{n_k}.
 \tag{2}
$$

Replacing $h(N)$ by $\max(h(N),N^{-1/4})$ makes both sequences in (1)–(2) diverge. The theorem addresses arbitrary $h\to0$, in particular the decreasing functions in the revised formulation of the conjecture.

## The finite entropy construction

We recall the relevant finite estimate of Denisov and Kupin and then identify the additional approximation step. In their sign convention the real Schur parameters $\gamma_j=-\alpha_j$ give the monic recursion
$$
 \Phi_{j+1}(z)=z\Phi_j(z)+\gamma_j\Phi_j^*(z),\qquad
 \Phi_j^*(z)=z^j\overline{\Phi_j(1/\bar z)} .
$$
Write $\varphi_j=\kappa_j\Phi_j$, $\kappa_j>0$. The classical identities, as used in  [Denisov and Kupin (2013), (2.1)–(2.2)](https://people.math.wisc.edu/~denissov/entropy4.pdf), are
$$
 \int\log w_\mu\,dm=\sum_{j\ge0}\log(1-|\gamma_j|^2),
 \qquad
 \kappa_j^2=\prod_{i=0}^{j-1}(1-|\gamma_i|^2)^{-1},
 \tag{3}
$$
where $w_\mu$ is the absolutely continuous density of $\mu$. The degree-$J$ Bernstein–Szegő approximant $|\varphi_J^*|^{-2}\,dm$ is a strictly positive continuous probability density. Its first $J$ parameters and all moments of orders $|l|\le J$ agree with those of $\mu$, its later parameters are zero, and its logarithmic integral is the first $J$ terms of (3). The approximants converge weakly to $\mu$ by moment agreement and trigonometric polynomial approximation.

Denisov and Kupin [Denisov and Kupin (2013), Lemma 2.1 and (2.8)–(2.10) in the revised manuscript](https://people.math.wisc.edu/~denissov/entropy4.pdf) proved the following finite estimate. For every sufficiently small $L>0$, there are arbitrarily large integers $M$ and numbers $0\le x_1,\ldots,x_M<1$ such that, for absolute constants $C,c>0$,
$$
 \sum_{i=1}^M x_i^2\le CL^2,\qquad
 \Gamma_M:=\frac{S_M e^{S_M}}{\sum_{j=1}^M e^{S_j}}
 \ge c L^4\sqrt M,\qquad S_j=\sum_{i=1}^jx_i.
 \tag{4}
$$
In particular $S_M\to\infty$ along these choices, as $\Gamma_M\le S_M$. We use (4) as the nontrivial finite input.

Fix a conjugation-symmetric Bernstein–Szegő probability $\mu_0=w_0\,dm$. Among the unbounded available $M$ for a fixed $L$, choose one parity with infinitely many values, and choose $J$ of that same parity beyond the last nonzero parameter of $\mu_0$. Thus $N=J+M$ is even. Extra old parameters are zero, and $|\varphi_J^*|^{-2}=w_0$. Keep the first $J$ parameters of $\mu_0$, append $\gamma_{J+i-1}=x_i/2$ for $1\le i\le M$, and set all subsequent parameters zero. This defines a Bernstein–Szegő probability $\mu_1$. By (3) and $-\log(1-x^2/4)\le x^2/3$ for $0\le x<1$,
$$
 \int\log w_{\mu_1}\,dm\ge\int\log w_0\,dm-C_0L^2
 \tag{5}
$$
for an absolute $C_0$. All its $\kappa_j$ are bounded above by a constant determined by the fixed base and an upper bound on $L$, and are at least 1.

Let $B=|\Phi_J(\mu_0)(1)|>0$; the zeros of orthogonal polynomials for infinite-support circle measures lie in the open disk. The real recurrence at $1$ yields
$$
 |\Phi_{J+j}(\mu_1)(1)|=B\prod_{i=1}^j(1+x_i/2).
$$
Using $y-y^2/2\le\log(1+y)\le y$ gives
$$
 B^2 e^{S_j-CL^2/4}\le |\Phi_{J+j}(1)|^2\le B^2 e^{S_j}.
$$
Define the kernel
$$
 K_{N-1}(z,\zeta)=\sum_{i=0}^{N-1}\varphi_i(\mu_1)(z)
 \overline{\varphi_i(\mu_1)(\zeta)},\qquad K=K_{N-1}(1,1).
$$
The preceding bounds imply
$$
 MB^2\le K\le C_{\mu_0,J}B^2\sum_{j=1}^M e^{S_j}.
 \tag{6}
$$
For the lower bound use degrees $J,\ldots,J+M-1$ and $\kappa_i\ge1$. For the upper bound absorb the fixed old contribution and the $j=0$ term, using $S_j$ nondecreasing. Thus $\tau=1/K\to0$.

Temporarily put $\sigma=(\mu_1+\tau\delta_1)/(1+\tau)$. The point-mass perturbation formula, used in the proof of  [Denisov and Kupin (2013), Lemma 2.2](https://people.math.wisc.edu/~denissov/entropy4.pdf), is
$$
 \Phi_N(\sigma)(z)=\Phi_N(\mu_1)(z)
 -\frac{\tau\Phi_N(\mu_1)(1)}{1+\tau K}K_{N-1}(z,1).
 \tag{7}
$$
Indeed the right side is monic, and orthogonality to every polynomial of lower degree for $\mu_1+\tau\delta_1$ follows by the reproducing property of the kernel. At $1$ it is half the old value. For all sufficiently large $M$,
$\log^+|\Phi_N(\sigma)(1)|\ge S_M/4$, since its logarithm is bounded below by
$\log(B/2)+S_M/2-CL^2/8$.
Writing $t=\tau/(1+\tau)$ for the mass at $1$, we obtain, by (4) and (6),
$$
 \begin{split}
 t|\Phi_N(\sigma)(1)|^2\log^+|\Phi_N(\sigma)(1)|
 &\ge c_{\mu_0,J}\Gamma_M\\
 &\ge c'_{\mu_0,J}L^4\sqrt M .
 \end{split}
 \tag{8}
$$
The constants are positive for any fixed base and $J$. They need not be uniform in successive stages. Since a monic norm is at most 1 for a circle probability, $\kappa_N(\sigma)\ge1$. The function $u^2\log^+u$ is nondecreasing, and $u^2\log u\ge-1/(2e)$ for all $u\ge0$. The contribution at the atom therefore gives
$$
 \varepsilon_N(\sigma)\ge c'_{\mu_0,J}L^4\sqrt M-1/(2e).
 \tag{9}
$$
This is the finite spike mechanism of Denisov and Kupin. Its cost in logarithmic integral, by (5), is
$$
 \int\log w_\sigma\,dm\ge\int\log w_0\,dm-C_0L^2-\log(1+\tau).
 \tag{10}
$$

## A total-variation estimate for the approximants

Weak limits of absolutely continuous probabilities need not be absolutely continuous. To retain that property in the iteration, we bound each Bernstein–Szegő approximant of $\sigma$ in total variation relative to the *previous* density $w_0$.

Set $r=|\varphi_J^*(\mu_0)|^2=1/w_0$, a positive trigonometric polynomial of degree at most $J$. The moment agreement of $\mu_1$ and $\mu_0$ gives $\int r\,d\mu_1=1$. If $v=|\varphi_P^*(\sigma)|^{-2}$ with $P\ge J$, the moment and product identities give
$$
 Z:=\int rv\,dm=\int r\,d\sigma=\frac{1+\tau r(1)}{1+\tau},
 \qquad
 \int\log v\,dm\ge\int\log w_0\,dm-C_0L^2-\log(1+\tau).
 \tag{11}
$$
In particular $q=rv/Z$ is a probability density, and its relative entropy in the order $D(m\Vert q\,dm)$ satisfies
$$
 \begin{split}
 0\le D(m\Vert q\,dm)&=-\int\log q\,dm\\
 &=\log Z+\int\log w_0\,dm-\int\log v\,dm\\
 &\le C_0L^2+\log(1+\tau r(1)).
 \end{split}
 \tag{12}
$$
The last step uses $\log Z+\log(1+\tau)=\log(1+\tau r(1))$. The classical Pinsker inequality gives $\|q-1\|_1\le\sqrt{2D(m\Vert q\,dm)}$. As $v=Zw_0q$, we have
$$
 \|v-w_0\|_1\le\|w_0\|_\infty
 \left[ Z\sqrt{2(C_0L^2+\log(1+\tau r(1)))}+|Z-1|\right].
 \tag{13}
$$
Here $|Z-1|\le\tau|r(1)-1|$. Crucially (13) is uniform in $P\ge J$. Given any positive allowances for logarithmic loss and $L^1$ change, first take $L$ small, then $M$ arbitrarily large along (4), so that $\tau$ is small; (11)–(13) meet both allowances. For this fixed $L,J$, the coefficient of $\sqrt M$ in (9) is positive. We can make $M$ larger still, with $N=J+M\sim M$, to exceed the target $h(N)\sqrt N$ by any fixed margin.

For $P\ge N$, the degree-$N$ orthonormal polynomial for $v\,dm$ equals that for $\sigma$. Since the integrand of its entropy is continuous, weak convergence of these approximants to $\sigma$ preserves any strict entropy lower bound for sufficiently large $P$. The density $v$ also satisfies (11)–(13), regardless of the size of $P$. This is how the finite spike is put in a purely absolutely continuous measure with controlled variation from the previous stage. All parameters and the atom at $1$ respect conjugation symmetry.

## The interval and simultaneous finite witnesses

For any conjugation-symmetric probability $\rho$ on $\mathbb T$ with infinite support, let $\widetilde\rho$ be its pushforward under $x=(z+z^{-1})/2$. For $N=2n$, the Szegő transformation used in  [Denisov and Kupin (2013), Corollary 3.2](https://people.math.wisc.edu/~denissov/entropy4.pdf) is
$$
 p_n((z+z^{-1})/2)
 =\frac{\kappa_{2n}(\rho)\,z^{-n}[\Phi_{2n}(z)+\Phi_{2n}^*(z)]}
 {\sqrt{2(1+\Phi_{2n}(0))}} .
 \tag{14}
$$
Indeed $z^{-n}(\Phi_{2n}+\Phi_{2n}^*)$ is a real symmetric Laurent polynomial of degree $n$ in $x$, with positive leading coefficient since $|\Phi_{2n}(0)|<1$. Orthogonality to $z^j$ for $|j|<n$ follows from $\int z^{j-n}\Phi_{2n}\,d\rho=0$ and its conjugate for the reversed term. The two norms agree and their cross inner product equals $\Phi_{2n}(0)\|\Phi_{2n}\|_2^2$, by extracting the leading coefficient of $\Phi_{2n}^*$. This gives the normalization in (14).

At $z=1$ the formula gives
$$
 |p_n(1)|=\sqrt{\frac{2}{1+\Phi_{2n}(0)}}|\varphi_{2n}(1)|
 \ge|\varphi_{2n}(1)|\ge|\Phi_{2n}(1)|.
$$
For $\rho=\sigma$ the atom at $1$ retains its mass $t$ under the map, so by (8) and $u^2\log u\ge-1/(2e)$ the signed interval entropy is also at least $c'_{\mu_0,J}L^4\sqrt M-1/(2e)$. For $P\ge N$, the pushforward of the Bernstein–Szegő approximant agrees with the first $2n$ real moments of $\widetilde\sigma$, since powers of $\cos\theta$ of degree at most $2n$ involve only Fourier modes $|j|\le 2n$. Hence its $p_n$ is unchanged. Weak convergence preserves its strict entropy lower bound just as on the circle. We can thus choose the *same* large $P$ to achieve both desired finite lower bounds, since $h(N/2)\to0$ as well.

## An absolutely continuous limit

Fixed-degree entropy is continuous in total variation near a probability with a positive-definite moment Gram matrix. Indeed the lower coefficients of the monic degree-$d$ polynomial solve $Ga=-b$ for the Gram matrix of degrees $0,\ldots,d-1$. On either $\mathbb T$ or $[-1,1]$ all moment entries vary continuously in total variation. Inversion is continuous at the invertible $G$, so monic polynomials converge uniformly; their positive squared norms converge, and hence the orthonormal polynomials converge uniformly as well. Since $u^2\log u$ extends continuously at zero and is uniformly continuous on bounded intervals, the entropy integral is continuous under these changes. Here the total-variation norm is $\sup_{|f|\le1}|\int f\,d(\rho-\rho')|$, equal to $L^1$ distance for densities. Pushforward cannot increase it.

Choose positive budgets $\ell_k$ with $\sum_k\ell_k<\delta$. Start with $w_0=1$. Inductively choose a positive allowance $a_k$ for the $L^1$ change, with
$$
  a_k\le 2^{-k-1}\eta,\qquad
  a_k\le 2^{-(k-i+1)}r_i\quad(1\le i<k),
 \tag{15}
$$
where $r_i>0$ are the preservation radii chosen at the earlier stages. In the finite construction use the preceding Bernstein–Szegő density as base, first choose $L$, then $J$ of the required parity, and then choose $M$ arbitrarily large. By (9), (11)–(13) and Section 4, we can ensure the log-loss is at most $\ell_k$, the $L^1$ change is at most $a_k$, and both the temporary signed entropies at new even degree $N_k=2n_k>N_{k-1}$ exceed their targets in (1)–(2) by at least 2. Now take a large Bernstein–Szegő approximant $w_k$ of this temporary measure, retaining both margins at least 1. It satisfies
$$
 \|w_k-w_{k-1}\|_1\le a_k,\qquad
 \int\log w_k\,dm\ge\int\log w_{k-1}\,dm-\ell_k.
 \tag{16}
$$
Choose $r_k>0$ such that every probability within total-variation radius $r_k$ of $w_k\,dm$ retains both inequalities, using the fixed-degree continuity just established. This completes the induction.

The $L^1$ changes are summable, so $w_k$ converges in $L^1(m)$ to a nonnegative probability density $w$, preserving conjugation symmetry and $\|w-1\|_1<\eta$. For every $i$, (15) gives
$$
 \|w-w_i\|_1\le\sum_{k>i}a_k\le r_i/2<r_i,
$$
hence both inequalities survive at the selected degrees. To prove the Szegő condition, use the lower semicontinuous nonnegative function
$F(u)=u-1-\log u$ on $u>0$, with $F(0)=+\infty$.
Along an almost everywhere convergent subsequence, Fatou's lemma and normalization give
$$
 \int F(w)\,dm\le\liminf_k\int F(w_k)\,dm
 =\liminf_k\left[-\int\log w_k\,dm\right]
 \le\sum_k\ell_k<\delta
$$
(where the lower limit is along that subsequence). Thus $w>0$ almost everywhere, $\log^-w$ is integrable since on $w<1$ it equals $F(w)+1-w$, and $\log^+w\le w$ is integrable. The probability normalization implies $-\int\log w\,dm<\delta$. The limit measure is precisely $w\,dm$, with no singular part. This proves the theorem.

## The earlier interval characterization

The pushforward of the constructed density is
$$
 W(x)=\frac{w(e^{i\arccos x})}{\pi\sqrt{1-x^2}},
 \qquad -1<x<1.
$$
It is a positive almost everywhere probability density with
$\int_{-1}^1\log W(x)(1-x^2)^{-1/2}\,dx>-\infty$, because after the change of variables $x=\cos\theta$ both $\log w$ and $\log\sin\theta$ are integrable. Thus it is a Szegő weight on the interval.

In the 2006 list of open problems of Baratchart et al. [Baratchart et al. (2006)](https://emis.de/ft/18860), the addendum to Question 5.5 (p. 516, contributed by Martínez-Finkelshtein) asks whether the expansion
$$
 I[\lambda_n,\nu_n]=\log2-\frac1{2n}+o(n^{-1})
 \tag{17}
$$
characterizes Szegő weights. Here $\lambda_n$ is the normalized zero-counting measure of $p_n$, $\nu_n=p_n^2W\,dx$, and $I$ is logarithmic mutual energy with kernel $\log(1/|x-y|)$. The source's equation (5.2) on p. 515 gives the signed entropy
$$
 E_n=-\int p_n^2\log p_n^2\,W\,dx
     =-2\log\gamma_n+2nI[\lambda_n,\nu_n],
 \tag{18}
$$
where $\gamma_n$ is the positive leading coefficient of $p_n$.

Take $h(n)=n^{-1/4}$ in the theorem. By (2), $E_{n_k}\le-2n_k^{1/4}\to-\infty$. From (14), the leading coefficient of $p_n$ is
$\gamma_n=2^n\kappa_{2n}\sqrt{(1+\Phi_{2n}(0))/2}$.
By (3), $\kappa_{2n}$ tends to a finite positive limit and $\Phi_{2n}(0)\to0$, since the Schur parameters are square summable. Hence $\log\gamma_n=n\log2+O(1)$. Equation (18) yields
$$
 n\bigl(I[\lambda_n,\nu_n]-\log2\bigr)
 =\tfrac12 E_n+\log\gamma_n-n\log2 .
$$
Along $n_k$ this tends to $-\infty$, whereas (17) would require the limit $-1/2$. Thus the expansion fails for a purely absolutely continuous Szegő weight. This refutes the proposed characterization; no assertion is made about the other clauses of Question 5.5.

## Related Work

The finite block, point-mass construction, weak approximation, sharp finite-degree a.c. supremum and possibly singular infinite construction are credited to Denisov and Kupin [Denisov and Kupin (2013), Lemmas 2.1–2.2, Remark 2.4, Theorem 1.1 and Corollary 3.2](https://people.math.wisc.edu/~denissov/entropy4.pdf). Estimate (13) is the added step that guarantees one purely absolutely continuous limiting measure.

Beckermann et al. [Beckermann et al. (2004)](https://arxiv.org/abs/math/0311055) obtain the interval entropy upper bound and equality criteria, not the counterexample to (17). Aptekarev, Denisov and Tulyakov [Aptekarev, Denisov and Tulyakov (2016), Section 8](https://arxiv.org/abs/1402.1145v2) establish sharp fixed-degree entropy estimates in the Steklov class, with a lower density restriction. Denisov and Rush [Denisov and Rush (2017)](https://arxiv.org/abs/1601.03367v2) prove convergence when $w,w^{-1}\in\mathrm{BMO}$. Alexis, Aptekarev and Denisov [Alexis, Aptekarev and Denisov (2022), Corollary 1.4](https://arxiv.org/abs/1912.09377v2) prove $\varepsilon_N\to-\tfrac12\int\log w\,dm$ for Muckenhoupt $A_2$ weights. These stronger regularity assumptions are distinct from the unrestricted Szegő condition. Aptekarev's lecture [Aptekarev (2022), slide 18](https://www.jku.at/fileadmin/gruppen/194/CASAT2022/Aptekarev.pdf#page=18) asks a related entropy-tail question; we do not identify it with the original conjecture.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the exact original question, the mathematical arguments, the relevant prior work and the stated scope.

## Bibliography

Full bibliographic entries and clickable primary sources are in [refs.bib](refs.bib), including DOI and arXiv links for the original question and the related works cited above.
