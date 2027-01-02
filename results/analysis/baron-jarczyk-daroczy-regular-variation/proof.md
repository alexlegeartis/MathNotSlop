# Regularly varying nonreciprocal solutions of Daróczy's equation (2001)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1028. Alexey Kravatskiy. First published 23 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

## Abstract

We disprove the uniqueness of positive regularly varying solutions of Daróczy’s equation asked by Baron and Jarczyk (2001). For every positive continuous period-one profile $\psi$, we construct a positive continuous solution $f$ with $xf(x)=\psi(\log_2\log x)+o(1)$ as $x\to\infty$ and regular variation of index $-1$. The solution is strictly decreasing for Lipschitz profiles. Conversely every positive regularly varying solution in the measurable or Baire sense has index $-1$ and its slowly varying factor $L(x)=xf(x)$ satisfies $L(x^2)/L(x)\to1$.

Baron and Jarczyk [1], §6, pp. 21–22, ask whether reciprocal solutions are unique up to scale in Karamata’s regularly varying class for Daróczy’s equation
$$
 f(x)=f(x+1)+f(x(x+1)),\qquad x>0.
$$
The reciprocal solutions $f(x)=c/x$ ($c>0$) clearly satisfy this equation. We call a positive function regularly varying with index $\rho$ if $f(cx)/f(x)\to c^\rho$ as $x\to\infty$ for every fixed $c>0$; the usual Karamata class includes the Lebesgue measurability or Baire-property condition. We address precisely the regular-variation question, not the adjacent questions about convex, completely monotone or logarithmically convex solutions.
 
Positive nonreciprocal integer sequences were already constructed by Laczkovich and Redheffer [5] (see their published summary and [1], Theorem 6.1); they also connect such sequences to an oscillating integral equation. The earlier parametrization of general and continuous real-half-line solutions by an arbitrary function is attributed by Jarczyk [4], Remark 1, p. 84, to Z. Moszner (P283R1, Aequationes Mathematicae 32 (1987), p. 146); see also the survey [1], p. 22. Bartłomiejczyk [2], Theorem 1, studies general real-half-line solutions. Baron’s 1990 theorem, as recalled in [1], Theorem 6.2, forces reciprocity when the limit of $xf(x)$ exists. Our construction specifies a continuous periodic log-log asymptotic profile within the regularly varying class, rather than claiming first positive oscillation or the first parametrization of continuous solutions. We make no historical firstness claim.

**Theorem 1.** For every positive continuous period-one function $\psi:\mathbb R\to(0,\infty)$ there exists a positive continuous solution $f_\psi$ of Daróczy’s equation, regularly varying with index $-1$, such that $$xf_\psi(x)=\psi(\log_2\log x)+o(1)\qquad(x\to\infty).$$ It is nonreciprocal whenever $\psi$ is nonconstant, and it is strictly decreasing whenever $\psi$ is Lipschitz.

**Proof.**

### The averaging operator

For $x>0$ and $n=0,1,\ldots$ set

\[
z_n(x)=(x+n)(x+n+1),\qquad w_n(x)=\frac{x}{x+n}-\frac{x}{x+n+1}=\frac{x}{z_n(x)}.
\]

The positive weights sum to 1, with tail after $n=N-1$ equal to $x/(x+N)$, by telescoping. Jarczyk [4], proof of Theorem 1, p. 85, equation (6), already normalized a solution $F$ to $\Phi(x)=xF(x)$, obtaining the one-step relation
$$
\Phi(x)=\frac{x}{x+1}\Phi(x+1)+\frac{1}{x+1}\Phi(x(x+1)).
$$
The telescopic square-jump weights above are related to this precursor. We use their averaging operator directly on bounded functions on the positive half-line:

\[
(Kg)(x)=\sum_{n\ge0}w_n(x)g(z_n(x)).
\]

The series is absolutely convergent, K preserves constants and order, and if $|g-h|\le D$ on all next states $z_n(x)$, then $|Kg(x)-Kh(x)|\le D$. In particular K is a contraction in the uniform norm and preserves positive lower bounds. If g is continuous and bounded by B, the finite partial sums are continuous on $x>0$ and their tails are bounded by $Bx/(x+N)$, uniformly tending to zero on every bounded closed neighborhood inside the positive half-line. Thus K preserves continuity.

### Controlling the change of phase

The phase we aim to realize is $p(x)=\log(\log(\max(2,x)))/\log 2$. Clamping below 2 merely defines a harmless bounded seed $h_\psi(x)=\psi(p(x))$ on all positive x. Every next state satisfies $z_n(x)\ge x(x+1)>x$; once $x\ge2$ its logarithm at least doubles. More precisely, for $x\ge2$,

\[
0\le p(z_n(x))-p(x)-1
\le\frac{\log((x+n+1)/x)}{\log x\log 2}.
\tag{1}
\]

The lower bound follows from $\log z_n\ge2\log x$. For the upper bound, use $\log z_n\le2\log(x+n+1)$ and $\log v\le v-1$ on the ratio $\log z_n/(2\log x)$.

The key weighted logarithm estimate is

\[
\sum_{n\ge0}w_n(x)\log((x+n+1)/x)\le 1+1/x.
\tag{2}
\]

Here is a direct telescoping proof, which also proves convergence of this nonnegative series. Put $u=x+n$ and

\[
P_n=\frac{x}{u}\left(\log(u/x)+1+\frac1u\right)\ge0.
\]

Subtracting $w_n\log((u+1)/x)$ from $P_n-P_{n+1}$, and using $\log((u+1)/u)\le1/u$, leaves at least

\[
\frac{x}{u}-\frac{x}{u+1}\left(1+\frac1{u+1}\right)
=\frac{x}{u(u+1)^2}>0.
\]

Thus each nonnegative logarithmic term is at most $P_n-P_{n+1}$. Sum to $N-1$, discard the nonnegative $P_N$, and use $P_0=1+1/x$. This gives (2).

First suppose ψ is Lipschitz with constant M. Periodicity makes adding 1 to a phase immaterial. Applying (1) and (2) yields, for $x\ge2$,

\[
|Kh_\psi(x)-h_\psi(x)|\le\frac{A}{\log x},
\qquad A=\frac{2M}{\log 2}.
\tag{3}
\]

Let $K^k$ denote the k-fold iterate. All next states from $x\ge2$ have $\log z_n\ge2\log x$. The contraction estimate applied at those next states, followed by induction from (3), gives

\[
|K^{k+1}h_\psi(x)-K^kh_\psi(x)|\le
\frac{A 2^{-k}}{\log x}.
\]

Sum these successive differences. For any $j\ge k$ and $x\ge2$,

\[
|K^jh_\psi(x)-K^kh_\psi(x)|\le
\frac{2A 2^{-k}}{\log x}.
\tag{4}
\]

To propagate convergence down to all positive x, fix $\delta>0$. A jump at a state $y\ge\delta$ adds at least $\delta^2$, since $z_n(y)\ge y+y^2$. Consequently after N steps from $x\ge\delta$ every possible state is at least $\delta+N\delta^2$. In operator terms, if two bounded functions differ by at most D on $[\delta+N\delta^2,\infty)$, their N-fold averages differ by at most D on $[\delta,\infty)$, by induction on the number of averages. Choose N with $\delta+N\delta^2\ge2$. Apply this observation to (4) and write $K^{N+k}=K^N K^k$. The iterates are uniformly Cauchy on $[\delta,\infty)$ for each positive δ.

### Arbitrary continuous periodic profiles

A continuous period-one function is bounded and uniformly continuous: for close arguments reduce both by the same integer to a fixed compact interval, say $[-1,2]$, and use uniform continuity there. If $|\psi|\le B$, given $\epsilon>0$ choose $\delta>0$ such that changes of argument by less than δ change ψ by at most ε. The infimal convolution

\[
\phi(s)=\inf_{t\in\mathbb R}\{\psi(t)+M|s-t|\},
\qquad M=2B/\delta
\]

is a Lipschitz period-one function with $\psi-\epsilon\le\phi\le\psi$. Indeed if $|s-t|<\delta$ use uniform continuity, while otherwise $M|s-t|\ge2B\ge\psi(s)-\psi(t)$. The upper bound follows by $t=s$. The triangle inequality gives Lipschitz continuity by comparing the two infima; translating both s,t by 1 proves periodicity. In particular φ approximates ψ uniformly, and its seed approximates $h_\psi$ uniformly. Every iterate of K preserves that uniform bound on the difference. Approximate ψ with error $\epsilon/4$ and use (4) after entry into the large-state regime for the Lipschitz approximant. The triangle inequality shows that $K^kh_\psi$ is uniformly Cauchy on $[\delta,\infty)$ for each $\delta>0$, without assuming any summability of ψ's modulus of continuity.

Define $g_\psi(x)=\lim_{k\to\infty}K^kh_\psi(x)$ on $x>0$. Completeness of the reals gives the pointwise limit; the uniform Cauchy estimate gives uniform convergence on each $[\delta,\infty)$, so $g_\psi$ is continuous. If $m=\min\psi>0$ and $B=\max|\psi|$, then $m\le K^kh_\psi\le B$ and hence $m\le g_\psi\le B$. (These extrema exist by periodicity and continuity on a period.)

Every next state from x lies in $[x,\infty)$, where the convergence is uniform. Passing to the limit in the contraction estimate gives $Kg_\psi=g_\psi$, since $K(K^kh_\psi)=K^{k+1}h_\psi$. Define $f_\psi=g_\psi/x$. Multiplying the harmonic identity by 1/x and using $w_n=x/z_n$ gives

\[
f_\psi(x)=\sum_{n\ge0}f_\psi(z_n(x)).
\]

Absolute convergence follows from boundedness of $g_\psi$ and summability of the weights. The corresponding series at x+1 is the shifted series at x, since $z_n(x+1)=z_{n+1}(x)$. Subtract them to obtain Daróczy's equation. This proves positivity and continuity as well.

For a Lipschitz profile, (4) with $k=0$ and $j\to\infty$ gives $|g_\phi(x)-h_\phi(x)|\le2A/\log x$ when $x\ge2$. For arbitrary ψ, use the approximant φ above: contraction and the limit give $|g_\psi-g_\phi|\le\epsilon$, and $|h_\psi-h_\phi|\le\epsilon$. Consequently

\[
|g_\psi(x)-\psi(\log_2\log x)|\le 2\epsilon+\frac{2A}{\log x}
\qquad(x\ge2),
\]

where A may depend on ε but not on x. Taking $x\to\infty$ and then $\epsilon\to0$ proves the asserted asymptotic profile.

For fixed $c>0$ the phase change $p(cx)-p(x)$ tends to zero, since for sufficiently large x both arguments exceed 2 and the difference is $\log(1+\log c/\log x)/\log 2$. Uniform continuity of ψ and the profile limit give $g_\psi(cx)-g_\psi(x)\to0$. As $g_\psi\ge m>0$, $f_\psi(cx)/f_\psi(x)\to1/c$, i.e. regular variation of index −1. Along $x_n=\exp(2^n 2^s)$ for any $s\in\mathbb R$ we have $p(x_n)=n+s$ eventually and hence $g_\psi(x_n)\to\psi(s)$. If $f_\psi$ were reciprocal its factor $g_\psi$ would be constant and all these limits equal. Nonconstant ψ excludes that. For example $\psi(s)=2+\cos(2\pi s)$ is positive, continuous, nonconstant and smooth, giving an explicit refutation of uniqueness.

### Strict decrease for Lipschitz profiles

For continuously differentiable periodic ψ the derivative is continuous and periodic, hence bounded; the mean-value theorem supplies a global Lipschitz constant M. More generally let ψ be Lipschitz with constant M and positive lower bound m. Choose $R\ge2$ so $M\le m\log R\log 2$. For $R\le x\le y$ the two inequalities $\log v\le v-1$, first for $\log y/\log x$ and then for $y/x$, imply

\[
0\le p(y)-p(x)\le\frac{y-x}{x\log x\log 2}.
\]

Thus $\psi(p(y))-\psi(p(x))\le M(p(y)-p(x))\le m(y-x)/x\le \psi(p(x))(y-x)/x$. Dividing by y proves that $\psi(p(x))/x$ is nonincreasing on $[R,\infty)$. Replace the initial seed by \(\tilde h(x)=h_\psi(\max(R,x))\). Its quotient by x is nonincreasing globally: below R the numerator is a positive constant, above R use the inequality just proved, and compare the two regions via R.

If $g(x)/x$ is nonincreasing and g bounded, then

\[
\frac{Kg(x)}x=\sum_{n\ge0}\frac{g(z_n(x))}{z_n(x)}
\]

is nonincreasing because each $z_n$ is increasing in x, and the sums converge absolutely. Induction therefore gives the same property for $K^k\tilde h(x)/x$. For each fixed $x>0$, all states after sufficiently many jumps exceed R by the deterministic increment estimate. The two seeds agree there, hence $K^k\tilde h(x)=K^kh_\psi(x)$ eventually (the same threshold propagation with D=0). Taking limits shows that $f_\psi$ is nonincreasing.

If $f(x)=f(y)$ for $0<x<y$, Daróczy's equation and nonincrease imply equality of the values at $x(x+1),y(y+1)$ as well: both summands on the x side dominate their counterparts on the y side. Iterate the map $t\mapsto t(t+1)$ on x and y to get diverging arguments $X_k,Y_k$ with $f(X_k)=f(Y_k)$. The two trajectories satisfy $Y_k\ge cX_k$ for $c=y/x>1$: it holds initially, and $Y(Y+1)\ge cX(X+1)$ when $Y\ge cX$ and $c\ge1$. Nonincrease then implies $f(cX_k)\ge f(Y_k)=f(X_k)$. This contradicts the proved regular variation ratio $f(cX_k)/f(X_k)\to1/c<1$. Hence decrease is strict. $\square$

## Necessary index and slow-factor condition

**Theorem 2.** If $f:(0,\infty)\to(0,\infty)$ satisfies Daróczy’s equation and is regularly varying in the Lebesgue measurable or Baire sense, then its index is $-1$ and the slowly varying factor $L(x)=xf(x)$ satisfies $L(x^2)/L(x)\to1$.

**Proof.** Let $f>0$ satisfy the equation and be regularly varying of index ρ in the measurable or Baire sense. We use exactly two established regular-variation facts: the uniform convergence theorem (Bingham–Goldie–Teugels [3], §1.4 and Theorem 1.5.2, p. 22, compact positive multipliers), and Potter's bound ([3], Theorem 1.5.6(iii), p. 25). The former gives uniform convergence of $f(ux)/f(x)$ to $u^\rho$ on every compact subinterval of $(0,\infty)$; for $\rho>0$ no boundedness near zero is needed for compact positive multipliers, by modifying an initial segment (or reducing to the slowly varying function). The latter, with A=2 and both orders of x,y, implies that for every $\epsilon>0$, eventually

\[
\tfrac12 x^{\rho-\epsilon}\le\frac{f(x^2)}{f(x)}\le 2x^{\rho+\epsilon}.
\tag{5}
\]

Indeed take $y=x^2$, $x\ge1$ so $y/x=x$. For the upper bound the maximum of the two exponents is $x^{\rho+\epsilon}$; for the lower bound exchange x,y, use the maximum $(1/x)^{\rho-\epsilon}$, and reciprocate the positive inequality. BGT explicitly discusses the measurable and Baire cases in §1.4. No Lebesgue integral of a merely Baire-property function is used.

A finite telescope avoids integrability conditions entirely. For $x\ge2$ let $N=\lfloor x\rfloor$. Then $x/2\le N\le x$ and $N/x\to1$. The equation gives exactly

\[
f(x)-f(x+N)=\sum_{n=0}^{N-1}f(z_n(x)).
\tag{6}
\]

For these summands $1\le z_n(x)/x^2\le6$. Uniform convergence on [1,6], applied at the base point $x^2$, gives positive constants c,C such that eventually

\[
cN f(x^2)\le \sum_{n<N} f(z_n(x))\le CN f(x^2).
\tag{7}
\]

For example, the positive function $u^\rho$ on [1,6] has lower bound $\min(1,6^\rho)>0$ and upper bound $\max(1,6^\rho)$; use uniform error less than half the lower bound. Since $f(x+N)>0$, (6) and the lower bound in (7) imply $xf(x^2)/f(x)\le2/c$. If $\rho>-1$ choose ε smaller than $\rho+1$ in (5), which makes this bounded ratio diverge. Thus $\rho\le-1$.

On the other hand $x+N=(1+N/x)x$, with multiplier tending to 2. The same compact uniform convergence gives $f(x+N)/f(x)\to2^\rho\le1/2$. Hence eventually the left side in (6) is at least $f(x)/4$. The upper bound in (7) implies $xf(x^2)/f(x)\ge1/(4C)$. If $\rho<-1$, choose ε smaller than $-1-\rho$ in (5), which makes this positively bounded ratio tend to zero. Therefore $\rho=-1$. The factor $L(x)=xf(x)$ is then slowly varying because $L(cx)/L(x)=cf(cx)/f(x)\to1$ for each fixed $c>0$.

Now at this index the exact normalized sum is especially simple. For any given $\epsilon>0$, eventually uniformly for $n<N$,

\[
\left|\frac{f(z_n(x))}{f(x^2)}-\frac{x^2}{z_n(x)}\right|\le\epsilon .
\]

Sum, divide by x, and use $N/x\le1$. The normalized model sum is precisely

\[
\sum_{n<N}\frac{x}{z_n(x)}
=1-\frac{x}{x+N}\longrightarrow\tfrac12.
\]

Since ε was arbitrary, $S(x)=\sum_{n<N}f(z_n(x))/(xf(x^2))\to1/2$. Equation (6) gives $S(x)\cdot xf(x^2)/f(x)=1-f(x+N)/f(x)\to1/2$. Dividing by S(x) gives $xf(x^2)/f(x)\to1$, exactly $L(x^2)/L(x)\to1$. This covers the full measurable-or-Baire regular-variation scope without a tail-integration hypothesis. $\square$

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/d4e29bbe6974e8b7c15c2efc5e9acb228802f7d6/results/analysis/baron-jarczyk-daroczy-regular-variation/lean) verifies the full construction, positivity, continuity, nonreciprocity and regular variation, with strict decrease for Lipschitz profiles, without external mathematical inputs (grade A for the negative answer to the original question). The necessity companion uses exactly two generic established inputs: the compact uniform convergence theorem and the two-sided square-ratio consequence of Potter’s bound, both in Bingham–Goldie–Teugels [3], Theorems 1.5.2 and 1.5.6(iii). Both use the stated Lebesgue measurable or Baire-property regularity, not arbitrary nonmeasurable functions. No particular asymptotic profile or desired index is assumed. The full note therefore has grade B coverage. All 18 accepted modules were independently replayed; all 153 audited declarations use standard Lean axioms.

## AI Usage

OpenAI Dot developed the log-log profile construction, deterministic averaging proof, finite telescoping necessity argument and Lean formalization.

## AI Reviewers

A separate OpenAI Dot review reconstructed the revised argument, checked the source scope, earlier literature and exact classical inputs, and independently replayed all accepted Lean modules. This is AI review.

## Revision history

The revision replaces the infinite random-trajectory construction by locally uniform deterministic averaging and replaces the tail-integral argument by a finite telescope, preserving positivity, strict monotonicity and the asymptotic results. Earlier parametrizations and the one-step harmonic relation are now explicitly credited. The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/baron-jarczyk-daroczy-regular-variation/note.pdf) remains available.

## References

[1] Karol Baron and Witold Jarczyk. Recent results on functional equations in a single variable, perspectives and open problems. *Aequationes Mathematicae*, 61(1–2):1–48, 2001.
[doi:10.1007/s000100050159](https://doi.org/10.1007/s000100050159)

[2] Lech Bartłomiejczyk. [Some remarks on the Daróczy equation](https://journals.us.edu.pl/index.php/AMSIL/article/view/14207). *Annales Mathematicae Silesianae*, 9:47–63, 1995.

[3] N. H. Bingham, C. M. Goldie, and J. L. Teugels. *Regular Variation*. Encyclopedia of Mathematics and its Applications, vol. 27. Cambridge University Press, 1987.
[doi:10.1017/CBO9780511721434](https://doi.org/10.1017/CBO9780511721434)

[4] Witold Jarczyk. [On a problem of Z. Daróczy](https://journals.us.edu.pl/index.php/AMSIL/article/view/14285). *Annales Mathematicae Silesianae*, 5:83–90, 1991.

[5] M. Laczkovich and R. Redheffer. Oscillating solutions of integral equations and linear recursions. *Aequationes Mathematicae*, 41(1):13–32, 1991.
[doi:10.1007/BF02227438](https://doi.org/10.1007/BF02227438)
