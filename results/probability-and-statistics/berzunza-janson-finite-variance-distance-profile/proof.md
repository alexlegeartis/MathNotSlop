# Original question

For a tree of size $n$, let $\Lambda_n(k)$ count its ordered vertex pairs at distance $k$, and interpolate linearly. Write $H_\alpha$ for the uniform Hölder norm of order $\alpha$.

> Does the uniform expected squared Hölder bound for $n^{-3/2}\Lambda_n(\sqrt n\,\cdot)$ hold assuming only a finite second offspring moment? *[Berzunza Ojeda and Janson, Problem 15.18 and (15.69) (2020)](https://arxiv.org/pdf/2009.00572v1#page=43); Problem 15.18 and (206) in the published version.*



**Theorem 1**. *Let the Galton–Watson offspring law be critical, nondegenerate, and of finite variance. For every $0<\alpha<1$, $$\sup_{n:\mathbb P(|T|=n)>0}
 \mathbb E\bigl\|n^{-3/2}\Lambda_n(\sqrt n\,\cdot)\bigr\|_{H_\alpha}^{2}
 <\infty .$$*



Nondegeneracy excludes the deterministic one-child law, for which no finite size is admissible. There is no restriction on the lattice span. The theorem does not include the Lipschitz endpoint.

# Bounds inside the disk

Let $\Phi(u)=\mathbb E u^\xi$ be the offspring generating function, $A(z)=\mathbb E z^{|T|}$, $\sigma^2=\operatorname{Var}\xi$, and $$A=z\Phi(A),\qquad w=z\Phi'(A),\qquad
 d=\gcd\{j>0:\mathbb P(\xi=j)>0\}.$$ The Dwass identity (Dwass 1969) and the lattice local central limit theorem give $\mathbb P(|T|=n)\sim
d(\sigma\sqrt{2\pi})^{-1}n^{-3/2}$ on $n\equiv1\bmod d$. Write $A(z)=z A_*(z^d)$. Its size coefficients satisfy $[u^j]A_*(u)\sim C j^{-3/2}$ with $C=1/(\sigma\sqrt{2\pi d})$. Comparing with the coefficients of $1-\sqrt{1-u}$ gives $$1-A_*(u)=2\sqrt\pi C\sqrt{1-u}
            +o(\sqrt{|1-u|}) \qquad (|u|\le1,\ u\to1).$$ Indeed the difference of the two coefficient sequences is $o(j^{-3/2})$; since both series vanish after subtracting their values at $1$, use $|1-u^j|\le\min(j|1-u|,2)$ and split the sum at a fixed large $j$ and at $j=|1-u|^{-1}$. We obtain $1-A(z)\sim(\sqrt2/\sigma)\sqrt{1-z}$. The coefficients of $\Phi''$ are summable, so integrating $\Phi''$ along the segment from $A$ to $1$ gives $1-w(z)\sim\sqrt2\sigma\sqrt{1-z}$. Both limits are uniform inside the closed disk and use the square root with positive real part.

Let $s=\min_{\zeta^d=1}|z-\zeta|$. The expansions near $1$ hold at each lattice root by $A(\zeta z)=\zeta A(z)$ and $w(\zeta z)=w(z)$. Away from these roots, compactness gives strict uniform upper bounds below one for $|A|$ and $|w|$. In fact, equality in the triangle inequality for $A(z)$ on the unit circle requires all admissible sizes to have the same phase, and every sufficiently large size in the correct residue occurs. Also $|w|\le \Phi'(|A|)<1$ whenever $|A|<1$. Thus, uniformly for $|z|<1$, $$1-|A|,\ 1-|w|\gtrsim\sqrt s,\qquad |1-w|\lesssim\sqrt s.$$ For $|x|=1$ put $a=|1-x|$, $b=a+\sqrt s$. Then $|1-xw|,|1-\bar xw|\gtrsim b$: the lower bound is $1-|w|$, and when $a\ge 2|1-w|$ the triangle inequality also supplies $a/2$. Finally, $$|\Phi''(A)|\lesssim1,\qquad
 |\Phi'''(A)|\lesssim s^{-1/2},\qquad
 |\Phi''''(A)|\lesssim s^{-1}.$$ For the last two estimates, use the summable coefficients of $\Phi''$ and $\sup_{j\ge k} j(j-1)\cdots(j-k+1) r^{j-k}
 =O((1-r)^{-k})$ for $r<1$, $k=1,2$.

# A coefficient bound

For a rooted tree write $P_x=\sum_v x^{d(o,v)}$ and $Q_x=\sum_{u,v}x^{d(u,v)}$. Use $B,C,D,E,F$ for the expected generating functions of $P_x,P_xP_y,Q_x,Q_xP_y,Q_xQ_y$, respectively, each weighted by $z^{|T|}$, and take $y=\bar x$. The root-branch recurrences of (Berzunza Ojeda and Janson 2020, Appendix C) give $$\begin{aligned}
 |B|&\lesssim b^{-1},&
 |C|,\ |D|&\lesssim s^{-1/2}b^{-2},\\
 |E|&\lesssim s^{-1/2}b^{-4},&
 |F|&\lesssim s^{-3/2}b^{-4}.
 \end{aligned}$$ Here is the bound on each recurrence. The denominator for $B$ is $1-xw$; those for $C,D$ are $1-w$, with numerators bounded by a constant times $1+|B|+|B|^2$. For $E$ the denominator is $1-yw$, and the largest numerator terms are of types $\Phi''DB,\Phi''CB,\Phi'''B^3$; the remaining terms contain only $C,D,B^2,B$ with bounded coefficients. For $F$ the denominator is $1-w$. The numerator’s terms of greatest possible order are $$\Phi''D^2,\quad \Phi''EB,\quad \Phi'''DB^2,\quad
 \Phi'''CB^2,\quad \Phi''C^2,\quad \Phi''''B^4 .$$ The others are bounded by these orders or by the bounds for $A,B,C,D,E$ and $\Phi'''B^3$. All displayed products are $O(s^{-1}b^{-4})$: in particular $s^{-1/2}b^{-5}$ from $EB$ is at most $s^{-1}b^{-4}$, since $b\ge\sqrt s$. This checks the use of (C.10), (C.13)–(C.18), (C.21)–(C.22) and (C.25)–(C.26) without continuation outside the unit disk.

Use Cauchy’s coefficient formula on $|z|=e^{-1/n}$. Near a lattice root, $s\asymp n^{-1}+v$, where $v$ is its angular distance. If $a\ge n^{-1/2}$, the integral of $s^{-3/2}b^{-4}$ around all roots and away from them is $O(\sqrt n\,a^{-4})$. Dividing by the admissible size probability gives $\mathbb E|Q_x(T_n)|^2\lesssim n^2 a^{-4}$. For $a<n^{-1/2}$, the estimate $|Q_x|\le n^2$ suffices. The constants can absorb the finitely many small admissible sizes. With $x=e^{i\theta}$, $|\theta|\le\pi$, this proves $$\mathbb E\left|\sum_k e^{ik\theta}\Lambda_n(k)\right|^2
 \lesssim n^4 \min\{1,(\sqrt n\,|\theta|)^{-4}\}.$$

# The Hölder bound

The discrete Fourier–Hölder estimate of (Berzunza Ojeda and Janson 2020, Lemma 15.17), with the rescaling in the theorem, bounds the expected squared seminorm by a constant times $$n^{\alpha-3}\int_{-\pi}^{\pi}|\theta|^{2\alpha+1}
    \mathbb E\left|\sum_k e^{ik\theta}\Lambda_n(k)\right|^2 d\theta
 \;\lesssim\;
 \int_{\mathbb R}|u|^{2\alpha+1}\min\{1,|u|^{-4}\}\,du .$$ This is finite exactly in the stated range of positive exponents below one. The normalized interpolant is nonnegative, with integral at most one on the half-line, so its value at any point is bounded by one plus its Hölder seminorm by averaging over a unit interval to the right. This also controls the sup norm.

# Related Work

Berzunza Ojeda and Janson proved the Fourier–Hölder estimate and the uniform bound under a finite fourth moment (Berzunza Ojeda and Janson 2020, 2022). Their Remark C.3 identifies some room in the derivative estimates. The argument here uses their exact root-branch recurrences with only finite variance, taking a Cauchy circle inside the disk rather than requiring analytic continuation. The independent Brownian continuum results are in the companion [note](https://github.com/alexlegeartis/MathNotSlop/tree/main/results/probability-and-statistics/berzunza-janson-crt-distance-profile). We do not address their Problem 15.19 or Appendix Problem C.4 here.

# AI Usage

OpenAI Dot developed the inside-disk proof: the lattice-uniform Abelian estimate, finite-variance bounds on the marked generating functions, and the final Cauchy and Fourier estimates.

# AI Reviewers

An independent OpenAI research agent checked the original hypotheses and the complete proof, including periodic sizes and the uniform coefficient bound. The review also identified the direct simplification $s^{-1/2}b^{-5}\le s^{-1}b^{-4}$.





Berzunza Ojeda, Gabriel, and Svante Janson. 2020. “The Distance Profile of Rooted and Unrooted Simply Generated Trees.” <https://arxiv.org/abs/2009.00572v1>.





———. 2022. “The Distance Profile of Rooted and Unrooted Simply Generated Trees.” *Combinatorics, Probability and Computing* 31: 368–410. <https://doi.org/10.1017/S0963548321000304>.





Dwass, Meyer. 1969. “The Total Progeny in a Branching Process and a Related Random Walk.” *Journal of Applied Probability* 6: 682–86. <https://doi.org/10.2307/3212112>.




