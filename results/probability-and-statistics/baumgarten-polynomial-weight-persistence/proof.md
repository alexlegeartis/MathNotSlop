# Original question

Write $S_n=\sum_{i=1}^n a_i\xi_i$ for independent copies $\xi_i$ of a nondegenerate centered random variable of finite variance, and let $a_i>0$. Baumgarten (Baumgarten 2013) conjectured that if $a_n\asymp n^p$ for $p>0$, then

> $$\Pr(S_j\le0,\ j=1,\ldots,n)\asymp n^{-p-1/2}.$$ *[Baumgarten, Conjecture 1, Chapter 6, p. 129 (2013)](https://d-nb.info/1035276445/34#page=129).*

The thesis uses $\asymp$ for two-sided constant comparability and excludes degenerate random variables in its notation section. We reverse signs and use the weak nonnegative convention.



**Theorem 1**. *Let $v=\mathbf E\xi_i^2>0$, $B_n^2=v\sum_{i=1}^n a_i^2$, and $\tau=\inf\{j\ge1:S_j<0\}$. If $a_i\asymp i^p$ with $p>-1/2$, then $$\Pr(\tau>n)\sim \sqrt{\frac{2}{\pi}}\,
 \frac{\mathbf E[-S_\tau]}{B_n},
 \qquad 0<\mathbf E[-S_\tau]<\infty .$$*



The standard deviation $B_n$ is of order $n^{p+1/2}$. If the weights oscillate within comparability bounds, $B_n/n^{p+1/2}$ need not have a limit.

# A uniform bound on comparable-weight blocks

Fix $0<l\le u<\infty$, and consider blocks whose weights $b_i$ belong to $[l,u]$. Two estimates, uniform over these weights, are $$\begin{aligned}
 \sup_z\Pr\left(\sum_{i=1}^m b_i\xi_i\in[z,z+w]\right)
  &\le C(w+1)/\sqrt m,\qquad w\ge0,\label{eq:conc}\\
 \Pr\left(x+\sum_{i=1}^j b_i\xi_i\ge0,\
                  1\le j\le m\right)
  &\le C(x+1)/\sqrt m,\qquad x\ge0.\label{eq:surv}
\end{aligned}$$ For <a href="#eq:conc" data-reference-type="eqref" data-reference="eq:conc">[eq:conc]</a>, finite nonzero variance gives $\lvert\mathbf E e^{it\xi_1}\rvert\le e^{-ct^2}$ near zero. Majorize the interval indicator by a constant times a rescaled $(\sin z/z)^2$ centered at the interval midpoint, at width $w+K$ for sufficiently large fixed $K$. Its triangular Fourier transform is supported in a frequency interval where the characteristic-function bound applies to each $b_i\xi_i$. Integration bounds the interval probability by $C(w+K)\int e^{-c'mt^2}\,dt$, giving <a href="#eq:conc" data-reference-type="eqref" data-reference="eq:conc">[eq:conc]</a> also for atomic laws.

For <a href="#eq:surv" data-reference-type="eqref" data-reference="eq:surv">[eq:surv]</a>, choose $0<\eta<L$ with $\nu=\Pr(\eta\le \xi_1\le L)>0$. For $R\ge1$ let $g(x)=\mathbf E[(u\xi_1^- -R-x)_+]$ for $x\ge0$, and $\rho(s)=g((s-uL)_+)$ for $s\ge0$. Then $$\int_0^\infty \rho(s)\,ds
 =uL g(0)+\tfrac12\mathbf E[(u\xi_1^--R)_+^2]
 \longrightarrow0
 \quad (R\to\infty).$$ Choose $A$ with $A\nu(l\eta)^2/2\ge2$, then choose $R$ so large that $A\int\rho\le1$. Define a concave function $h$ by $$h'(x)=1+A\int_x^\infty\rho(s)\,ds\quad(x\ge0),
 \qquad h(0)=Rh'(0),$$ and extend it affinely to $x<0$ with slope $h'(0)$. For $x\ge0$, $x\le h(x)\le C(x+1)$, and $h'(0)\le2$.

Let $b\in[l,u]$. On $\{\eta\le\xi_1\le L\}$ the segment from $x$ to $x+b\xi_1$ has curvature $-h''\ge A g(x)$. Hence the expected gap between its tangent at $x$ and $h(x+b\xi_1)$ is at least $A\nu(l\eta)^2 g(x)/2$. Replacing $h$ by zero at negative endpoints adds at most $h'(0)\mathbf E[(-R-x-b\xi_1)_+]\le2g(x)$. The centered increment cancels the tangent’s linear term. Thus $h$, set to zero on killing, is superharmonic for every allowable $b$.

At time $m$, survivors whose endpoint exceeds $\varepsilon\sqrt m$ have probability at most $C(x+1)/(\varepsilon\sqrt m)$ by this barrier. For the remaining survivors, condition through $j=\lfloor m/2\rfloor$ and apply <a href="#eq:conc" data-reference-type="eqref" data-reference="eq:conc">[eq:conc]</a> to the independent suffix. Their probability is at most $C'(\varepsilon+m^{-1/2})$ times the probability of survival through $j$. Choose $\varepsilon$ small and then $m$ large so the multiplier is at most $1/4$. Induction using $\sqrt{m/j}\le\sqrt3$ and the trivial bound for bounded $m$ gives <a href="#eq:surv" data-reference-type="eqref" data-reference="eq:surv">[eq:surv]</a>. The argument also applies with $-\xi_i$.

# Summability of the stopped overshoot

For $0<\delta\le1$, let $p_n^\delta$ be the probability that $S_i+\delta>0$ through $n$, and $U_n^\delta$ the expectation of $S_n+\delta$ on this event. At $\delta=0$ use the weak survival condition $S_i\ge0$. In either convention $$U_n^\delta-U_{n-1}^\delta
 =\mathbf E[-(S_n+\delta);\text{first killing at } n]\ge0.$$ We bound this increment uniformly in $\delta$.

Split the first $n-1$ steps into three consecutive blocks of nearly equal length, and let $m$ be the first length. If the walk survives through $n-1$ with height in $[0,a_n y]$, the first block must survive. The last block read backwards with negated increments, divided by $a_n$ and started at $y$, must stay nonnegative: its height at any backward step is at least the forward height divided by $a_n$. The scaled weights in the last two blocks lie in a fixed interval $[l,u]$, since their indices are comparable to $n$. The reversed-block event has probability at most $C(y+1)/\sqrt n$ by <a href="#eq:surv" data-reference-type="eqref" data-reference="eq:surv">[eq:surv]</a> and is independent of the first block. Conditional on the first and last blocks, the middle sum must lie in an interval of length $a_ny$. By <a href="#eq:conc" data-reference-type="eqref" data-reference="eq:conc">[eq:conc]</a> it supplies another factor $C(y+1)/\sqrt n$. Dropping all constraints except the first block gives the competing bound $p_m^\delta$.

Conditional on $Y=\xi_n^-$, an overshoot at time $n$ can be at most $a_nY$ and needs the preceding endpoint bound with $y=Y$. Consequently $$U_n^\delta-U_{n-1}^\delta
 \le C a_n p_m^\delta
       \mathbf E\min\{Y,Y(Y+1)^2/n\}.\label{eq:inc}$$ For $\delta=1$, Denisov–Sakhanenko–Wachtel (Denisov, Sakhanenko, and Wachtel 2018, Theorem 1) gives $p_m^1\sim\sqrt{2/\pi}\,U_m^1/B_m$ at the constant boundary $-1$. Their Lindeberg assumption holds because $\max_{i\le m}a_i/B_m\to0$ and $\xi_i$ has finite variance, and positive survival follows by choosing only positive increments. Since $B_m\asymp B_n$ and $U_m^1\le U_{n-1}^1$, <a href="#eq:inc" data-reference-type="eqref" data-reference="eq:inc">[eq:inc]</a> gives $U_n^1\le(1+C r_n)U_{n-1}^1$, where $$r_n=\frac{a_n}{B_n}\,
          \mathbf E\min\{Y,Y(Y+1)^2/n\}.$$ Now $a_n/B_n=O(n^{-1/2})$ and $\sum_{n\ge1}n^{-1/2}\min\{1,(y+1)^2/n\}\le C(y+1)$ by splitting at $(y+1)^2$. Thus $\sum_n r_n<\infty$ by the second moment. The product bound makes $U_n^1$ bounded, so $p_m^1\le C/B_m$. Since all $p_m^\delta\le p_m^1$, <a href="#eq:inc" data-reference-type="eqref" data-reference="eq:inc">[eq:inc]</a> now gives $U_n^\delta-U_{n-1}^\delta\le C r_n$ uniformly, including $\delta=0$. The limits $U_\infty^\delta$ therefore exist and the convergence is uniform for $0\le\delta\le1$. For fixed $n$, monotone convergence of the survival events as $\delta\downarrow0$ and dominated convergence of the endpoint expectation give $U_n^\delta\to U_n^0$. Hence $U_\infty^\delta\to U_\infty^0$, with $U_\infty^0\ge U_1^0>0$.

# The weak boundary

For every fixed $0<\delta\le1$, DSW at boundary $-\delta$ and $p_n^0\le p_n^\delta$ give $\limsup B_np_n^0\le\sqrt{2/\pi}\,U_\infty^\delta$. Let $\delta\downarrow0$ to obtain the desired upper bound. For the lower bound fix an integer $j$. Require weak survival through $j$, then strict positive survival over the suffix. Conditional on $S_j=x\ge0$, DSW at boundary $-x$ applies to that suffix, whose variance differs from $B_n^2$ by a fixed term. Its mean surviving height is at least $x$ by the stopped overshoot identity. Fatou’s lemma therefore gives $$\liminf_{n\to\infty} B_np_n^0
 \ge \sqrt{2/\pi}\,\mathbf E[S_j;\tau>j].$$ Send $j\to\infty$. It follows that $\tau<\infty$ almost surely, and the stopped overshoot identity and monotone convergence identify $U_\infty^0=\mathbf E[-S_\tau]$. This completes the proof without discarding any atoms at zero.

# Related Work

Aurzada and Baumgarten (2011, Theorems 1.2, 3.2 and 3.3) established the power-law exponent for increasing polynomially comparable weights under an exponential-moment condition. Their constant-order lower bound holds for polynomially comparable weights assuming a moment of order $\alpha>\max\{4p+2,4\}$, while the upper bound allowed a logarithmic factor. Denisov, Sakhanenko, and Wachtel (2018, Theorem 1 and Example 2) obtained the exponent under the second moment and a slowly varying factor for regularly varying weights. Their Corollary 11 and Example 12 ensure convergence to a positive finite constant for pure polynomial weights under an additional one-sided squared logarithmic moment condition. We use their first-passage representation and prove finite positive stopped overshoot for all polynomially comparable weights with only a second moment, including the weak boundary.

# AI Usage

OpenAI Dot developed the integrated-tail barrier and the three-block overshoot estimate, and used them to remove the slowly varying uncertainty in the first-passage representation.

# AI Reviewers

An independent OpenAI research agent checked the superharmonic barrier, the factorization of the three-block bound, summability with only a second moment, and the separate argument at the weak boundary. The original thesis notation and the scope of the first-passage theorem were checked separately.





Aurzada, Frank, and Christoph Baumgarten. 2011. “Survival Probabilities of Weighted Random Walks.” *ALEA, Latin American Journal of Probability and Mathematical Statistics* 8: 235–58. <https://alea.math.cnrs.fr/articles/v8/08-13.pdf>.





Baumgarten, Christoph. 2013. “Persistence of sums of independent random variables, iterated processes and fractional Brownian motion.” PhD thesis, Technische Universität Berlin. <https://d-nb.info/1035276445/34>.





Denisov, Denis, Alexander Sakhanenko, and Vitali Wachtel. 2018. “First-Passage Times for Random Walks with Nonidentically Distributed Increments.” *The Annals of Probability* 46 (6): 3313–50. <https://doi.org/10.1214/17-AOP1248>.




