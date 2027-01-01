# The mode of the divisor-count function (2019)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 26 December 2026; revised 1 January 2027.

## Abstract

We determine the asymptotic location of every mode of the divisor-count function on the integers up to $x$, answering the 2019 MathOverflow question posed by user514014 beyond the previously established divergence. Every eventual mode is a power of two, with exponent $\log\log x+c$ rounded down up to a vanishing uncertainty. The maximal frequency is asymptotic to $C x/\sqrt{2\pi\log\log x}$ for explicit constants $C>1/2$ and $c$. The normalized modal value does not tend to a single constant. The proof uses uniform Selberg–Delange estimates, a second-order coefficient expansion and adjacent comparisons.

For a positive integer $n$, write $\tau(n)$ for its number of positive divisors. For positive integers $x$, let $N_x(d)=\#\{1\le n\le x:\tau(n)=d\}$ and let $M(x)$ be any maximizer of $N_x$. In 2019, MathOverflow user514014 asked:

> Is an asymptotic formula known for $M(x)$, and if not, does $M(x)$ at least tend to infinity?
>
> [MathOverflow 342473, 25 September 2019](https://mathoverflow.net/questions/342473/what-is-known-about-the-mode-of-the-number-of-divisors-le-x?r=31) [10] (paraphrased).

The edited question acknowledges the divergence argument suggested by Stanley Yao Xiao, with a related comment by Greg Martin [10]. The remaining issue is the asymptotic location. In earlier work on the same question, the Left to Solve statements and proofs [6, 7] formalize divergence, not this more precise location.

We encode two families of counts: all values with a specified $2$-adic valuation, and those values that are powers of two. Both have a common Poisson scale, with distinct analytic factors. A second-order expansion will first separate the two families and then permit comparison of adjacent powers of two. Set $\lambda=\log\log x$ and 

$$
F(z)=\frac1{\Gamma(z)}\prod_p\left[(1-p^{-1})^z
       \sum_{j\ge0}z^j p^{-(2^j-1)}\right],\qquad
C=F(1),\quad c=F'(1)/C.
$$

Here $1/\Gamma$ is entire, including at the poles of $\Gamma$; the product converges locally uniformly as shown below.

**Theorem 1.** There is a constant $K>0$ such that, for all sufficiently large integers $x$, every maximizer $M(x)$ is $2^k$ and satisfies 

$$
\lambda+c-1-K/\lambda\le k\le\lambda+c+K/\lambda.
$$

If the distance of $\lambda+c$ from the integers exceeds $K/\lambda$, then $k=\lfloor\lambda+c\rfloor$. At most two consecutive exponents can maximize the frequency. Moreover 

$$
\max_d N_x(d)\sim Cx/\sqrt{2\pi\lambda},\qquad C>1/2.
$$

The ratio $M(x)/(\log x)^{\log 2}$ has subsequential limits $2^{c-\alpha}$ for every $0<\alpha<1$, regardless of the choice of maximizer. In particular it has no constant limit.

*Proof.* *Generating functions and the analytic input.* Associate to $n$ its valuation $v_2(\tau(n))$. Define the multiplicative coefficients $a_z(n)=z^{v_2(\tau(n))}$ and $f_z(n)=a_z(n)\mathbf 1_{\{\tau(n)\text{ is a power of }2\}}$, with $z^0=1$, and polynomials $A_x(z)=\sum_{n\le x} a_z(n)$ and $F_x(z)=\sum_{n\le x}f_z(n)$. Since $\tau(p^e)=e+1$, the local coefficients are respectively $z^{v_2(e+1)}$ and $z^{v_2(e+1)}\mathbf 1_{\{e+1\text{ power of }2\}}$. Denote either local coefficient by $L_z(e)$. The Euler factor after removing $\zeta(s)^z$ is $(1-p^{-s})^z\sum_e L_z(e)p^{-es}$. Its coefficients are 

$$
b_z(p^e)=\sum_{j=0}^e \frac{\prod_{i=0}^{j-1}(i-z)}{j!}\, L_z(e-j).
$$

The constant coefficient is 1 and the linear coefficient vanishes. For any positive integer $R\ge2$ and $|z|\le R$, the absolute values of both kinds of local coefficient are bounded by $(e+1)^R$. The binomial coefficient in the last display has the same bound: induction using $|j-z|/(j+1)\le(j+R)/(j+1)\le(1+1/(j+1))^R$ suffices. Thus $|b_z(p^e)|\le(e+1)^{2R+1}$. On the half-plane $\Re s\ge3/4$, writing $q=p^{-3/4}$, the sum of all nonconstant absolute coefficients is bounded by $D_Rq^2$; the constant $D_R$ exists because $q\le3/4$ and a polynomial times a fixed geometric sequence is summable. Finite Euler products and $\prod_p(1+D_Rp^{-3/2})\le\exp(D_R\sum_p p^{-3/2})$ give the uniform bound $\sum_n |b_z(n)|n^{-3/4}\le K_R$. In particular the weighted absolute convergence hypothesis of Selberg's theorem holds (the factor $(\log(2n))^{R+3}n^{-1/4}$ is bounded).

The generalized binomial series [5, Eq. 4.6.7](https://dlmf.nist.gov/4.6.E7) identifies these residual series with the local factors after multiplication by $(1-p^{-s})^z$. Equivalently, on $\Re s>1$ the original Dirichlet series equals $\zeta(s)^z G(s,z)$, where $G(s,z)=\sum_n b_z(n)n^{-s}$: multiplication of the absolutely convergent local series gives the coefficient identity, and $\sum_n|b_z(n)|n^{-3/4}<\infty$ allows the Euler product for $G$ at $s=1$. The ordinary generalized divisor series for $\zeta(s)^z$ is absolutely convergent for $\Re s>1$ (for $|z|\le2$ its prime-power coefficients are bounded by $e+1$). The uniform estimate needed below is consequently a direct application of the classical Selberg–Delange theorem. We use Selberg [8, Theorem 2, pp. 84–85], also restated as Theorem B in [2, p. 401, Eqs. (2.4)--(2.6)]. If $A,F$ are the respective Euler factors at $s=1$, divided by $\Gamma(z)$, it gives, uniformly for $|z|\le2$, 

$$
\begin{aligned}
A_x(z)&=xe^{(z-1)\lambda}A(z)+O(xe^{(\Re z-2)\lambda}),\\
F_x(z)&=xe^{(z-1)\lambda}F(z)+O(xe^{(\Re z-2)\lambda}).
\end{aligned}
 \tag{1}
$$

The same cancellation estimate on every bounded $z$-disk proves normal convergence of the local power series and Euler products. The ordinary normal convergence theorems for holomorphic series and products [4, Lemma 3.18, Theorem 10.5] justify holomorphicity and differentiation (absolute convergence of derivative series follows by Cauchy estimates on a slightly larger disk); the reciprocal Gamma factor is entire. Reindexing the $f$ factors by $e=2^j-1$ gives the displayed $F$. From $A_x(1)=x$ and Selberg–Delange, $A(1)=1$. The density of squarefree integers is $6/\pi^2$ [3, §2.4.3, Eq. (2.16), p. 70], and each such integer has divisor count a power of two. Hence the limit of $F_x(1)/x$ is real and lies in $[6/\pi^2,1]$. This proves $C>1/2$.

The logarithmic derivative of the normally convergent Euler product at 1 supplies 

$$
c=\gamma+\sum_p\left(\log(1-p^{-1})+
 \frac{\sum_{j\ge0}j p^{-(2^j-1)}}{\sum_{j\ge0}p^{-(2^j-1)}}\right).
$$

Indeed every local factor at 1 is strictly positive, and $\Gamma(1)=1$, $\Gamma'(1)=-\gamma$ [5, Eq. 5.7.4](https://dlmf.nist.gov/5.7.E4). Here $\gamma=\lim_{n\to\infty}(\sum_{j=1}^n j^{-1}-\log n)$ is Euler's constant. The derivative series of the local factors converge absolutely and locally uniformly; the log-derivative series of the product converges absolutely by the same normal-convergence theorem, using a small disk around 1 at which the factors are nonzero. This proves absolute convergence and shows that $c$ is real.

*Uniform central expansion.* Selberg [8, Theorems 3–4, pp. 85–86] already gives the generic coefficient extraction with radius $k/\lambda$ and a first-order central approximation. To locate adjacent modal classes we need the sharper normalized remainder below, obtained by retaining the second-order term. Put $P_\lambda(k)=e^{-\lambda}\lambda^k/k!$. We first give a single coefficient estimate that applies to any entire $H$. For $r=k/\lambda\in[1/2,3/2]$, write $H(z)=\sum_{j\ge0} h_j z^j$. The exponential coefficient convolution gives exactly 

$$
\frac{[z^k]e^{\lambda z}H(z)}{\lambda^k/k!}
 =\sum_{j\ge0} h_j r^j \theta(k,j),
 \qquad \theta(k,j)=\begin{cases}\prod_{i=0}^{j-1}(1-i/k),& j\le k,\\0,&j>k.\end{cases}
$$

For $j\le k$, the first two Bonferroni inequalities applied to independent events of probabilities $i/k$ give 

$$
0\le\theta(k,j)-1+\frac{j(j-1)}{2k}\le\frac{j^4}{8k^2}.
$$

For $j>k$, the product is zero and $S=j(j-1)/(2k)\ge1$, so $0\le S-1\le S^2/2\le j^4/(8k^2)$ as well. Cauchy's coefficient bound on the fixed circle of radius 2 bounds $|h_j|\le D2^{-j}$. Hence the error can be summed against $r^j$ with a uniform bound, and the leading terms sum to $H(r)-r^2 H''(r)/(2k)=H(r)-rH''(r)/(2\lambda)$. This proves the normalized error $O(\lambda^{-2})$ without a Gaussian expansion.

Put $B=A-F$ and $B_x=A_x-F_x$. For $H=A,F,B$ and the corresponding polynomial $H_x$, the uniform Selberg–Delange remainder on $|z|=r$ contributes at most $Dx e^{k-2\lambda}r^{-k}$ to the coefficient. Dividing by $xP_\lambda(k)$ gives $O(k e^{-\lambda})=O(\lambda^{-2})$ by Stirling's formula [5, Eq. 5.11.3](https://dlmf.nist.gov/5.11.E3). Thus the original count arrays all satisfy 

$$
[z^k]H_x(z)=xP_\lambda(k)\left(H(r)-\frac{rH''(r)}{2\lambda}+O(\lambda^{-2})\right)
 \tag{2}
$$

uniformly for $r\in[1/2,3/2]$. In applying this approximation to actual real coefficients we may take real parts of $H$ and its derivatives.

*Locating all modal classes near the central region.* For fixed $\epsilon>0$, any valuation class outside $|k/\lambda-1|<\epsilon$ has frequency $o(x/\sqrt{\lambda})$, uniformly in $k$. Indeed all coefficients of $A_x$ are nonnegative, so $[z^k]A_x\le s^{-k}A_x(s)$. Choose $s=1+d$ for the upper tail and $s=1-d$ for the lower tail, where $d=\min(\epsilon/2,1/2)>0$. By $\log s\ge 1-1/s$ one has $s\log s\ge s-1$. The strict comparison with $1+\epsilon$ or $1-\epsilon$, with the appropriate sign of $\log s$, makes $s-1-(1\pm\epsilon)\log s$ strictly negative. The Selberg–Delange estimates (1) at $s$ then give the claimed exponentially small upper bound.

Next take $k_0=\lfloor\lambda\rfloor$. Stirling's formula implies $\sqrt{2\pi\lambda}P_\lambda(k_0)\to1$. More generally this holds for $k=\lambda+O(1)$: the exponent $k-\lambda+k\log(\lambda/k)$ lies between $-(\lambda-k)^2/\lambda$ and 0, by the two elementary logarithm inequalities, and the square-root and Stirling ratios tend to 1. The central $F_x$ approximation gives the power-of-two class of normalized frequency tending to $C>1/2$. Every individual divisor-count class is bounded by its valuation class, so the preceding tail bound shows that the valuation of *every* mode is near $\lambda$.

To exclude non-powers of two, observe that every such class of valuation $k$ is bounded by $[z^k]B_x$. For nearby $k/\lambda$, its normalized coefficient satisfies $[z^k]B_x/(xP_\lambda(k))=1-C+o(1)$ uniformly, as the radius of the neighborhood shrinks and $x$ grows. The whole Poisson array is bounded by its term at $k_0$, since the exact adjacent ratio is $\lambda/(k+1)$. Fix $\eta=(C-1/2)/4>0$ and choose a sufficiently small fixed neighborhood, then sufficiently large $x$, so that these two bounds are $1-C+\eta$ and $(1+\eta)/\sqrt{2\pi\lambda}$ respectively. Their product in normalized units is at most $1/2$, using $1/2<C\le1$. This contradicts the strictly larger central power-of-two benchmark. Thus all modes eventually have the form $2^k$.

*Sharpening the location.* Write $R_k=N_x(2^k)/(xP_\lambda(k))$, $f(r)=\Re F(r)$ for real $r$, and $G=f'(1)=\Re F'(1)$; then $c=G/C$. The central expansion (2) reads $R_k=f(r)+u(r)/\lambda+O(\lambda^{-2})$ with $u(r)=-r f''(r)/2$. Smoothness and the mean value theorem give a common constant $D$ such that, uniformly for $r=k/\lambda$ and $(k+1)/\lambda$ in a sufficiently small neighborhood of 1, 

$$
|R_k-C|\le D(|r-1|+1/\lambda),\qquad
 |\lambda(R_{k+1}-R_k)-G|\le D(|r-1|+1/\lambda).
$$

For the second inequality, the $f$ term is $f'(t)$ for an intermediate $t$, and the $u$ term changes by $O(1/\lambda)$; multiplying both original errors by $\lambda$ leaves $O(1/\lambda)$. Shrink the fixed neighborhood so $R_k\ge C/2$ eventually. All modal exponents and both their neighboring exponents are then in it, since $k/\lambda\to1$ uniformly over modes.

At a modal exponent $k$, the comparisons $N_x(2^{k-1})\le N_x(2^k)$ and $N_x(2^{k+1})\le N_x(2^k)$, together with the exact Poisson adjacent ratios, give 

$$
(k-\lambda)R_{k-1}\le\lambda(R_k-R_{k-1}),\qquad
 \lambda(R_{k+1}-R_k)\le(k+1-\lambda)R_k.
$$

The right and left scaled differences are bounded, while $R_{k-1},R_k\ge C/2$, so $|k-\lambda|\le K_0$ for a uniform constant. Reinsert this bounded displacement into the two local estimates: $R_k,R_{k-1}=C+O(1/\lambda)$, and each scaled difference is $G+O(1/\lambda)$. Multiplying the errors by the bounded offsets preserves $O(1/\lambda)$. The two comparison inequalities therefore imply $(k-\lambda)C\le G+O(1/\lambda)$ and $(k+1-\lambda)C\ge G-O(1/\lambda)$. Division by $C>0$ proves the stated interval, uniformly over every maximizer. Away from the prescribed integer neighborhoods its only integer is $\lfloor\lambda+c\rfloor$, and its length is eventually strictly below 2. The bounded displacement gives $\log M(x)=(\log 2)\log\log x+O(1)$ for every modal choice. It also implies the maximum-frequency equivalent by the central Poisson estimate and $R_k\to C$.

*Oscillation and interpretation.* The function $\lambda(x)=\log\log x$ tends to infinity on positive integers and its successive increments tend to zero: for $x>1$, 

$$
0\le\log\log(x+1)-\log\log x\le 1/\log x.
$$

For a chosen $0<\alpha<1$, take the first index at which $\lambda(x)\ge m+\alpha-c$ for each sufficiently large $m$. The vanishing increment gives $\lambda(x)+c=m+\alpha+o(1)$. This argument avoids any assumption about rounding a huge real exponential. The lower endpoint is strictly between $m-1$ and $m$, and the upper endpoint is strictly between $m$ and $m+1$, so every modal exponent is $m$. Thus $M(x)/(\log x)^{\log2}=\exp((m-\lambda(x))\log2)\to2^{c-\alpha}$. Two distinct choices of $\alpha$ give different subsequential limits. This proves that a single equivalent with a constant multiplier is impossible, while precisely characterizing the location and scale requested in the historical question. ∎

## Related work

The 2018 Stack Exchange question by Nilotpal Kanti Sinha [9] concerned whether eight stays a mode; Gerry Myerson noted that sixteen eventually outnumbers eight. Erdős and Mirsky [1] study the distribution and number of distinct divisor-count values rather than the moving modal class. Selberg's general coefficient formula and first-order approximation [8, Theorems 3–4] underlie the analytic method. The above proof uses the particular valuation and power-of-two families, the explicit second-order term, exclusion of every nontrivial odd part and adjacent comparisons to derive the refined modal interval, its rounding away from the exceptional windows and the maximal frequency. No exact rule inside the exceptional windows is asserted.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/742019934402d0e765108f0469b600b0a7898cfa/results/number-theory/divisor-count-mode/lean) verifies the theorem for the actual divisor function on the integers and every modal choice, including the absolutely convergent constant formula and the oscillation claim. It relies on seven explicit established analytic inputs: the uniform Selberg–Delange theorem [8, 2], Stirling's formula, the generalized binomial series and the Gamma derivative at one [5], squarefree density [3], and the normal convergence theorems for holomorphic series and products [4]. The ordinary Dirichlet-series product identity is justified in prose; the particular residual weighted estimates, Euler factors and all coefficient and modal arguments are checked. The numerical approximations in the previous edition are not claimed as formally verified.

The existing [PaperLib Selberg–Delange formalization](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/NumberTheory/Analytic/SelbergDelange/Theorem.lean#L416-L424) covers a uniform $|w|\le1$ theorem for bounded coefficients under its analytic property P, rather than the $|z|\le2$ weighted absolute convergence statement used here with potentially unbounded coefficients. It is not imported in this proof. The earlier [Left to Solve formalization](https://github.com/lefttosolve2/open-math-agents/blob/8fdeed13c18ff8917a8e133814a844100a15e721/proofs/mo-342473.lean#L656) covers divergence alone. All thirty-four modules of the present formalization were independently replayed using Lean 4.33.1 with Mathlib; its analytic inputs remain explicit.

## AI Usage

OpenAI Dot developed the two-family coefficient comparison. During formalization the central estimate was recast using exact Taylor coefficient convolution and Bonferroni bounds, and the mode comparisons and subsequence argument were made explicit.

## AI Reviewers

Separate AI review checked the source question, the analytic hypotheses, coefficient estimates, every modal choice and oscillation, and independently replayed all thirty-four Lean modules. This is not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/number-theory/divisor-count-mode/note.pdf) established the same asymptotic theorem using a saddle-point argument. This revision presents the matched formalized proof, with precise prior coefficient and divergence credit, explicit established analytic inputs and no numerical approximations.

## References

[1] Paul Erdős and L. Mirsky. The distribution of values of the divisor function $d(n)$. *Proceedings of the London Mathematical Society*, s3-2(1):257–271, 1952. [doi:10.1112/plms/s3-2.1.257](https://doi.org/10.1112/plms/s3-2.1.257).

[2] V. C. Harris and M. V. Subbarao. On the divisor sum function. *Rocky Mountain Journal of Mathematics*, 15(2):399–412, 1985. [doi:10.1216/RMJ-1985-15-2-399](https://doi.org/10.1216/RMJ-1985-15-2-399).

[3] A. J. Hildebrand. [Introduction to Analytic Number Theory](https://eclass.uoa.gr/modules/document/file.php/MATH717/04.%20%CE%92%CE%BF%CE%B7%CE%B8%CE%AE%CE%BC%CE%B1%CF%84%CE%B1/Analytic-number-theory-Hildebrand.pdf). Math 531 lecture notes, University of Illinois, 2013.

[4] Alexander Nagel. [Math 722: Complex Analysis](https://people.math.wisc.edu/~ajnagel/Math722Spring2012.pdf). Lecture notes, University of Wisconsin–Madison, 2012.

[5] NIST. [Digital Library of Mathematical Functions](https://dlmf.nist.gov/). National Institute of Standards and Technology.

[6] pankajarm. [mo-342473](https://github.com/lefttosolve2/open-math-agents/pull/342210). Left to Solve, pull request 342210, 2026.

[7] pankajarm. [mo-342473](https://github.com/lefttosolve2/open-math-agents/pull/342280). Left to Solve, pull request 342280, 2026.

[8] Atle Selberg. Note on a paper by L. G. Sathe. *Journal of the Indian Mathematical Society, New Series*, 18(1):83–87, 1954. [doi:10.18311/jims/1954/17018](https://doi.org/10.18311/jims/1954/17018).

[9] Nilotpal Kanti Sinha. [Is eight is the most common number of divisors of integers?](https://math.stackexchange.com/questions/2774937/). Mathematics Stack Exchange, 2018.

[10] user514014. [What is known about the mode of the number of divisors $\le x$?](https://mathoverflow.net/questions/342473/). MathOverflow, 2019.
