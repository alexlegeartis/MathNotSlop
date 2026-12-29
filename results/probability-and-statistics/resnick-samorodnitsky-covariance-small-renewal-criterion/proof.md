# A small-renewal criterion for covariance asymptotics of on/off product models (2003)

Alexey Kravatskiy

Research led by OpenAI Dot

Research led by OpenAI Dot

## Abstract

We determine exactly when the long-time covariance asymptotic in the hierarchical on/off product model of Resnick and Samorodnitsky remains valid for on-duration tails of index $-\alpha$, $0<\alpha\le 1/2$. The criterion compares the contribution from a small number of renewal cycles with the combined scale of the off-duration residual tail and the reciprocal of the integrated on-duration tail. The large-number contribution follows from stable local limit theory, with an explicit periodic factor in the arithmetic case. For mean-one exponential off durations the criterion reduces to the classical strong renewal theorem. Smooth on-duration densities illustrating both validity and failure are given for every exponent in the stated range.

## Original question

Resnick and Samorodnitsky study limiting stationary processes obtained by taking products of independent on/off sources. Section 6.2 of [their paper](https://doi.org/10.1214/aoap/1069786502) treats the case in which the limiting on-duration distribution is proper but has infinite mean. Their equation (6.11) gives a covariance asymptotic for $1/2<\alpha\le 1$; Remark 6.5 (p. 1393) asks: "It is an open question to what extent (6.11) is true in the case $0<\alpha\le1/2$." They explicitly note that failure of an ordinary local renewal theorem need not by itself settle their question for the particular covariance kernel. We give a necessary and sufficient condition for that kernel, including the contribution from the off-duration residual tail.

## Setup and theorem

Let $R(t)$ be the limiting covariance at lag $t$ in the on/off product model of Resnick and Samorodnitsky. Write $F=F_{\rm on}^{(\infty)}$ and $G=F_{\rm off}$ for the limiting on-duration and off-duration probability laws on $[0,\infty)$, respectively. We use the same letters for the laws and their distribution functions, writing $\bar F(t)=1-F(t)$ and $\bar G(t)=1-G(t)$ for their tails. Assume $G(\{0\})=0$, $0<\mu=\int_0^\infty \bar G(x)\,dx<\infty$, and $\bar F(t)=t^{-\alpha}L(t)$ for all sufficiently large $t$, $0<\alpha\le1/2$, $L$ slowly varying. In particular $F$ has infinite mean. Put $m(t)=\int_0^t\bar F(s)\,ds$ and $H(t)=\mu^{-1}\int_t^\infty\bar G(s)\,ds$. Define functions to be zero for negative arguments unless otherwise specified. Set


$$
V=F*G,\quad U_V=\sum_{n\ge0}V^{*n},\quad
h(t)=\int_0^t\bar G(x)\bar G(t-x)\,dx,\qquad
g(t)=\int_{[0,t]}h(t-x)\,F(dx).
$$


Here $U_V$ is the renewal measure of the cycle length law $V$. Convolution powers of probability laws include $V^{*0}=\delta_0$; convolution of a function and measure denotes expectation of the shifted function. In the source, the finite-component on mean grows proportionally to the number of components, with positive proportionality constant $\mu_{\rm on}$. From equations (6.3)–(6.7), writing $b=\mu/\mu_{\rm on}$,


$$
R(t)\sim b e^{-2b}\{H(t)+E(t)\},\qquad E(t)=\mu^{-1}(g*U_V)(t).
$$


The problem is whether


$$
R(t)\sim b e^{-2b}\left(H(t)+\frac{C_\alpha}{m(t)}\right),\qquad
C_\alpha=\frac{\mu}{\Gamma(\alpha)\Gamma(2-\alpha)}. \tag{Q}
$$


This is exactly equation (6.11) of the original paper with the equilibrium residual off-duration tail $H=\bar F_{\rm off}^{(0)}$, and is equivalent to $E(t)-C_\alpha/m(t)=o(D(t))$, where $D(t)=H(t)+1/m(t)$.

The large-renewal contribution can be evaluated independently of any local regularity assumptions. What remains is a relative test involving only a finite sum of convolutions at each time. A geometric grouping of cycles also isolates the possible lattice phase. For this test, let


$$
W=\sum_{k\ge1}2^{-k}V^{*k},\quad A(t)=1/\bar W(t),\qquad
J_\delta(t)=\frac{g(t)+2\sum_{1\le n<\delta A(t)} (g*W^{*n})(t)}{\mu}
\quad(\delta>0).
$$


For each sufficiently large $t$, the sum defining $J_\delta(t)$ has only finitely many integer indices. The law $W$ is the geometric convolution of the cycle law. If $V$ is not supported on any subgroup $d\mathbb Z$, $d>0$, put $P(t)=1$. If it is supported on such a subgroup, let $d>0$ be its maximal span and put


$$
P(t)=\frac{d}{\mu^2}\sum_{j\in\mathbb Z}g(t-jd).
$$


In the arithmetic case the resulting function is continuous, bounded and $d$-periodic with mean one. In that case it is constant exactly when $G$ itself is supported on $d\mathbb Z$, as proved below.

**Theorem.** (Q) holds if and only if


$$
\lim_{\delta\downarrow0}\limsup_{t\to\infty} \frac{J_\delta(t)}{H(t)+1/m(t)}=0, \tag{S}
$$


and, in the case $P$ is nonconstant, the additional condition $m(t)H(t)\to\infty$ holds. This covers the full range $0<\alpha\le1/2$ of Remark 6.5, with no restriction on the tail of the off law beyond its finite positive mean. An equivalent single test is the same double limit with numerator $|J_\delta(t)+C_\alpha(P(t)-1)/m(t)|$. In the nonarithmetic case, no periodic condition is required. The test removes the contribution of the large renewal indices, whose asymptotic is universal.

Moreover, for every $\alpha\in(0,1/2]$, there are smooth positive-time on densities and a mean-one exponential off law for which (Q) holds, and others with $\limsup m(t)R(t)=+\infty$ so (Q) fails. For the exponential off law alone, (Q) is equivalent to the usual strong renewal theorem for $V$, which has existing explicit integrated-tail criteria. We use the abbreviation SRT for the strong renewal theorem.

## Proof of the criterion

### 1. Geometric grouping, regular variation and kernel

The grouped law $W$ is the distribution of a random sum of independent variables of law $V$, whose count $K$ is independent of the summands, with $\mathbb P(K=k)=2^{-k}$ for positive integers $k$. Let $K_1,K_2,\ldots$ be independent copies of $K$. For each integer $l\ge1$,


$$
\sum_{n=1}^l \mathbb P(K_1+\cdots+K_n=l)
=\sum_{n=1}^l 2^{-l}\binom{l-1}{n-1}=1/2.
$$


Thus $U_V=\delta_0+2\sum_{n\ge1}W^{*n}$. This identity is valid without any local regularity assumptions. Renewal measures are locally finite since positive cycle durations occur almost surely; for any $s>0$, the Laplace transform $\widehat V(s)=\int e^{-sx}V(dx)$ satisfies $\widehat V(s)<1$ and the mass on a bounded interval is bounded by an exponential times a convergent geometric series.

By the source's standard convolution-tail argument (p. 1391), $\bar V(t)\sim\bar F(t)$. For completeness, if $Y$ has law $G$ and $X$ has law $F$, for $0<\varepsilon<1$, $\mathbb P(X+Y>t)\le\bar F((1-\varepsilon)t)+\bar G(\varepsilon t)$, while the lower bound is $\bar F(t)$. Since $\bar G(\varepsilon t)=o(1/t)=o(\bar F(t))$ by finite mean and $\alpha<1$, let $\varepsilon\downarrow0$. Also


$$
1-\widehat W(s)=\frac{2(1-\widehat V(s))}{2-\widehat V(s)}\sim2(1-\widehat V(s)).
$$


The Laplace tail form of Karamata's theorem and its monotone converse give $\bar W(t)\sim2\bar F(t)$. Hence


$$
A(t)\sim\frac1{2\bar F(t)},\qquad m(t)\sim\frac{t\bar F(t)}{1-\alpha},
\qquad \frac{m(t) A(t)}{t}\longrightarrow\frac1{2(1-\alpha)}. \tag{1}
$$


Choose increasing norming numbers $a_n$ asymptotically inverse to $A$, with $n\bar W(a_n)\to1$. Then $a_n$ is regularly varying with index $1/\alpha>1$ and $S_n/a_n\Rightarrow Z_\alpha$ where $S_n$ is the sum of $n$ independent variables of law $W$ and $Z_\alpha$ has Laplace transform $\exp[-\Gamma(1-\alpha)s^\alpha]$ and a bounded uniformly continuous stable density $f_\alpha$.

The geometric grouping ensures the exact local limit convention. Write $\varphi_V,\varphi_W$ for characteristic functions. If $|\varphi_W(u)|=1$ at some $u\ne0$, equality in the triangle inequality for the geometric distribution implies $|\varphi_V(u)|=1$ and $\varphi_V(u)=\varphi_V(u)^2$; hence $\varphi_V(u)=1$. Conversely that condition implies $\varphi_W(u)=1$. Thus $W$ is nonlattice even in the sense of excluding support on every translated lattice whenever $V$ has no subgroup support, and otherwise $W$ has lattice span $d$ with no additional periodic phase; the two laws have exactly the same subgroup support condition.

Extend $\bar G$ by zero to the negative real numbers. This is a bounded integrable function, so $h=\bar G*\bar G$ is uniformly continuous, by the $L^1$ translation continuity bound $\|\bar G*(\bar G(\cdot+z)-\bar G)\|_\infty\le\|\bar G\|_\infty\|\bar G(\cdot+z)-\bar G\|_1$. Moreover $h(t)\le 2\mu\bar G(t/2)$. The right-hand side is integrable and nonincreasing on the positive half-line, so $h$ is directly Riemann integrable (that is, the upper and lower mesh sums over the half-line converge to its integral as the mesh tends to zero). Its integral is $\mu^2$ by Tonelli. The function $g=h*F$ is also uniformly continuous and directly Riemann integrable, with integral $\mu^2$. Indeed for any fixed mesh the sum of suprema of $h$ over shifted cells is uniformly bounded by twice that of unshifted cells (cover each shifted cell by two unshifted cells); for the convolution, the supremum of the integral is bounded by the integral of the supremum, and for tails use dominated convergence in $F$ with this uniform majorant. Uniform continuity ensures upper/lower sums agree on compact sets as the mesh decreases, and the same tail argument works uniformly for small meshes by comparison with a fixed coarse grid. In particular the periodic sum defining $P$ converges uniformly in a period, giving its continuity and boundedness. Integrating over a period, its mean is $d\mu^{-2}d^{-1}\int g=1$.

### 2. Large-index asymptotic

The Gnedenko lattice local limit theorem and Stone nonlattice local limit theorem in the stable domain of attraction yield, respectively,


$$
\sup_{j\in\mathbb Z}\left|a_n\,\mathbb P(S_n=jd)-d f_\alpha(jd/a_n)\right|\to0,
$$


or, for each fixed $b_0>0$,


$$
\sup_{x\in\mathbb R}\left|a_n\,P(S_n\in[x,x+b_0))-b_0 f_\alpha(x/a_n)\right|\to0.
$$


These are classical local limit theorems; see Bingham–Goldie–Teugels, Theorems 8.4.1–8.4.2, and Caravenna–Doney (2019), Section 2.3. Applied to $g$, they give


$$
\sup_{t\in\mathbb R}|a_n(g*W^{*n})(t)-\mu^2 P(t) f_\alpha(t/a_n)|\to0. \tag{2}
$$


In the lattice case, write the expectation as $\sum_j g(t-jd)\mathbb P(S_n=jd)$; the local-limit error is multiplied by uniformly bounded periodic sums. On $|t-jd|\le M$, uniform continuity of $f_\alpha$ permits replacing $f_\alpha(jd/a_n)$ by $f_\alpha(t/a_n)$; the remaining weights tend uniformly to zero as $M$ grows. In the nonlattice case approximate g from above and below by step functions on fixed fine cells, apply the uniform interval theorem, replace the density at shifted positions by that at t on finitely many cells, and use direct Riemann integrability for the tails and for mesh refinement. This proves (2) for all real $t$.

For fixed $\delta>0$, $\sum_{n\ge\delta A(t)} a_n^{-1}=O_\delta(A(t)/t)$ by Karamata summation and regular variation. Hence the errors in (2) summed over these indices are $o_\delta(A(t)/t)$, since the minimum $n$ tends to infinity. In the main term,


$$
\frac{t}{A(t)}\sum_{n\ge\delta A(t)}a_n^{-1}f_\alpha(t/a_n)\longrightarrow
I_\delta:=\int_\delta^\infty r^{-1/\alpha}f_\alpha(r^{-1/\alpha})\,dr. \tag{3}
$$


On a compact range $[\delta,M]$, this is the usual Riemann sum by the locally uniform regular variation of $a_n$ and $a_{\lfloor A(t)\rfloor}\sim t$. On $n\ge MA(t)$, use the bounded density and the Karamata estimate to bound the limsup of the normalized tail by a constant times $M^{1-1/\alpha}\to0$. Thus (3) holds. The full integral is


$$
I_0=\alpha\int_0^\infty y^{-\alpha} f_\alpha(y)\,dy
=\frac{\alpha}{\Gamma(\alpha)}
\int_0^\infty s^{\alpha-1}e^{-\Gamma(1-\alpha)s^\alpha}\,ds
=\frac1{\Gamma(\alpha)\Gamma(1-\alpha)}.
$$


All integrands are nonnegative, so the Mellin identity $y^{-\alpha}=\Gamma(\alpha)^{-1}\int_0^\infty s^{\alpha-1}e^{-sy}\,ds$ and Tonelli apply. In particular $0\le I_\delta\uparrow I_0$ as $\delta\downarrow0$.

By the exact geometric identity for $U_V$, $E(t)-J_\delta(t)$ is $2\mu^{-1}\sum_{n\ge\delta A(t),n\ge1}(g*W^{*n})(t)$. Combine (1)–(3) to conclude


$$
m(t)(E(t)-J_\delta(t))-\frac{\mu I_\delta}{1-\alpha}P(t)\longrightarrow0. \tag{4}
$$


The dependence on lattice phase in this assertion is exact; the error tends to zero uniformly in $t$ as $t\to\infty$, with fixed $\delta$. Define $C_\delta=\mu I_\delta/(1-\alpha)$, so $C_\delta\uparrow C_\alpha$.

### 3. Necessary and sufficient conditions

Since $m(t)D(t)\ge1$, (4) gives


$$
\lim_{\delta\downarrow0}\limsup_{t\to\infty}
\left|\frac{E(t)-C_\alpha/m(t)}{D(t)}-
\frac{J_\delta(t)+C_\alpha(P(t)-1)/m(t)}{D(t)}\right|=0, \tag{5}
$$


using $\|P\|_\infty<\infty$ and $C_\delta\to C_\alpha$. This proves the claimed equivalent single test.

If $P=1$, (5) directly proves the equivalence of (S) and (Q), since $J_\delta\ge0$. If $P$ is nonconstant, suppose (Q) holds and $m(t)H(t)\not\to\infty$. Then there is a sequence $t_k\to\infty$ with $m(t_k)H(t_k)\le B<\infty$. Because the continuous periodic $P$ has mean one and is nonconstant, pick a phase with $P(t)>1+\eta$ for some $\eta>0$. For each $k$ choose $s_k\in[t_k,t_k+d]$ of that phase. Since $H$ is nonincreasing and $m$ is regularly varying, $m(s_k)H(s_k)\le(1+o(1))B$. For fixed sufficiently small $\delta$, $C_\delta P(s_k)>C_\alpha+\eta'$ with $\eta'>0$. By (4) and nonnegativity of $J_\delta$, $\liminf_k m(s_k)E(s_k)\ge C_\alpha+\eta'$. Dividing $m(s_k)E(s_k)-C_\alpha$ by $1+m(s_k)H(s_k)$ contradicts (Q). Consequently $m(t)H(t)\to\infty$ is necessary. Under this condition the explicit periodic term in (5) divided by $D$ tends to zero, so (S) is necessary and sufficient. Thus the criterion applies to both arithmetic and nonarithmetic laws.

It remains to show that constancy of $P$ is decidable from the given off distribution. In the arithmetic case the supports of $F$ and $G$ lie in opposite cosets of $d\mathbb Z$. Indeed $\varphi_F(2\pi/d)\varphi_G(2\pi/d)=1$ forces each phase to be constant almost surely. Choose $r\in[0,d)$ so $G$ is supported in $r+d\mathbb Z$, $F$ in $-r+d\mathbb Z$. For $\omega=2\pi k/d\ne0$, using $\int e^{i\omega t}\bar G(t)\,dt=(\varphi_G(\omega)-1)/(i\omega)$ by Fubini's theorem, the Fourier coefficient of $P$ with positive-exponent convention is


$$
\frac1{\mu^2}\int_{\mathbb R}e^{i\omega t}g(t)\,dt
=\frac{2-2\cos(\omega r)}{\mu^2\omega^2}.
$$


It vanishes for all $k$ if and only if $r=0$, and a continuous periodic function with only the constant Fourier coefficient is constant. Thus $P=1$ if and only if $G(d\mathbb Z)=1$.

## Concrete positive and negative families; exponential-off criterion

Take $G=\mathrm{Exp}(1)$, so $\mu=1$, $H(t)=e^{-t}$, $h(t)=t e^{-t}$, and $m(t)H(t)\to0$. Denote $k(t)=e^{-t}\mathbf1_{t\ge0}$. Since $h=k*k$, and the law $V$ has density $k*F$, associativity for nonnegative measures yields


$$
E=k*(V*U_V)=k*(U_V-\delta_0).
$$


Accordingly $E(t+h_0)-E(t)+\int_t^{t+h_0}E(s)\,ds=U_V((t,t+h_0])$ for $t>0,h_0>0$ (differentiate in the distributional sense, or integrate the elementary exponential kernel). Here $V$ is absolutely continuous, so positive-time $U_V$ has no atoms. (Q) is equivalent to $E(t)\sim C_\alpha/m(t)$; this implies the SRT $U_V((t,t+h_0])\sim h_0 C_\alpha/m(t)$ for every fixed $h_0>0$ by the displayed identity and uniform additive-shift regular variation. Conversely if the SRT holds, then convolution against $k$ gives $E(t)\sim C_\alpha/m(t)$: first for a bounded lag $0\le t-x\le M$, partition into small intervals, use the SRT and Riemann integration; for $x\in[t/2,t-M)$ sum unit intervals with $U_V([x,x+1])\le C/m(x)\le C'/m(t)$, obtaining a bound $O(e^{-M}/m(t))$; for $x<t/2$ use $U_V([0,t])\le e/(1-\widehat V(1/t))=O(1/\bar V(t))$ and exponential smallness $e^{-t/2}$. Then $M\to\infty$. This proves exact equivalence with classical SRT for exponential $G$, not just sufficiency.

For positive examples let $F$ have smooth Pareto density $\alpha(1+x)^{-1-\alpha}$ on $x>0$. Then $V$ has density $\int_0^t e^{-(t-x)}\alpha(1+x)^{-1-\alpha}\,dx$, which is $O(t^{-1-\alpha})$ by splitting at $x=t/2$, and $\bar V(t)\sim t^{-\alpha}$. Thus the sufficient local bound for the SRT of Doney and Vatutin–Topchii, as recalled in Caravenna–Doney (2019), equation (1.15), applies and (Q) holds for every $\alpha$ in the requested interval.

For negative examples construct an absolutely continuous $F$ with density proportional to


$$
b_\alpha(x)+\sum_{j\ge j_0}j\,2^{-\alpha j}\,\phi(x-2^j),\qquad x>0,
$$


where $b_\alpha$ is any positive smooth integrable function eventually $x^{-1-\alpha}(\log x)^2$, and $\phi\ge0$ is a smooth probability density supported inside $(0,1/2)$. Choose a sufficiently large integer $j_0$. The bumps are disjoint and locally finite, so this is a smooth positive density on $(0,\infty)$; the sum of their masses is finite. Uniformly for $2^{j-1}\le t<2^j$, their total possible tail is $O(j2^{-\alpha j})=O((\log t)t^{-\alpha})$ by the geometric series with polynomial factor. By Karamata the base tail is asymptotic to a positive constant times $t^{-\alpha}(\log t)^2$; hence this is also the tail of $F$. The mean is infinite. At $t_j=2^j+1$, source equation (6.5) and the $\delta_0$ term of $U_V$ imply $E(t_j)\ge g(t_j)\ge c j2^{-\alpha j}$, since $h(u)=u e^{-u}$ is bounded below for $u\in[1/2,1]$. But $m(t_j)\asymp 2^{j(1-\alpha)}j^2$. Hence


$$
m(t_j)E(t_j)\ge c' j^3 2^{j(1-2\alpha)}\longrightarrow\infty
$$


for all $0<\alpha\le1/2$, including $\alpha=1/2$. Because $H$ is exponentially small and $R\sim b e^{-2b}(H+E)$, the limsup of $m(t)R(t)$ is infinite. This refutes the universal extension of equation (6.11) at every requested exponent even for smooth on densities and light off periods. The sparse-mass mechanism is classical (including the Williamson examples cited by the original); the point here is that the original model's positive covariance kernel preserves the peaks. No general novelty is asserted for ordinary renewal spikes.

Both example families are admissible limits of the original product process. Fix any desired $\mu_{\rm on}>0$, take a random $X$ with the constructed limiting law $F$, choose $M_n$ so $\mathbb E[\min(X,M_n)]=n\mu_{\rm on}$. The truncated expectation is continuous from zero to infinity by monotone convergence and infinite mean, so such $M_n$ exist and tend to infinity. Then $F_{\rm on}^{(n)}$, the law of $\min(X,M_n)$, meets (2.6), converges weakly to $F$, and has total limiting mass $q=1$ in (4.1). Fixed $\mathrm{Exp}(1)$ satisfies $G(\{0\})=0$. The source's product limit and equation (6.3) therefore apply.

## Relation to earlier work

The original paper identifies the covariance convolution, cites Williamson's examples of failure of ordinary local renewal, and obtains a lower bound. Stable local limit theorems, Karamata's theorem and the decomposition of a renewal sum into small and large indices are classical. [Caravenna and Doney](https://doi.org/10.1214/19-EJP319) prove a general necessary and sufficient integrated-tail condition for the ordinary strong renewal theorem (Theorem 1.4 and Sections 2.3 and 4.1 of their paper). Their equation (1.15) recalls a sufficient local-tail bound due to Doney (1997) in the arithmetic case and Vatutin and Topchii (2013) in the nonarithmetic case. Our criterion concerns the covariance of the hierarchical product model with arbitrary finite-mean off law: the relevant negligible part is tested relative to the combined residual scale rather than to the ordinary renewal scale alone, and a periodic factor can contribute. It is not a new local one-cycle tail characterization or a new ordinary strong renewal theorem.

The 2003 question and formulas were inspected in the indexed full text of the journal publication; the publisher's PDF could not be downloaded directly. A same-title Cornell technical report of January 2001 is catalogued, but its full text was inaccessible, so the exact earlier occurrence of the question is not asserted. [Cornell technical report](https://hdl.handle.net/1813/9161).

## AI Usage

OpenAI Dot developed the mathematical argument, examined the available literature, and prepared this note.

## AI Reviewers

A separate OpenAI Dot arithmetic research agent independently checked the full mathematical proof, the exact indexed primary question and the scoped priority evidence. This review is not formal verification or human peer review.
