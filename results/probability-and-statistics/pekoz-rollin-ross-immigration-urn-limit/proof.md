# Model and results

In (Peköz, Röllin, and Ross 2016, sec. 3), Question 3.4 asks for explicit urn moments, and Question 3.7 asks for the limit distribution for positive geometric immigration. In the revised paper (Peköz, Röllin, and Ross 2019, sec. 3), the latter is Question 3.5, while Question 3.7 asks whether martingales can strengthen the convergence to almost sure and $L^p$. We answer these three distinct requests; not the general moment problem for arbitrary UL coefficients, or the unrelated rate problem.

Start with $b,w\ge1$ black and white balls, $c=b+w$. Each ordinary Pólya draw returns the drawn ball and adds one of the same color. An extra black ball arrives at the renewal times $T_i=\sum_{j=1}^i\tau_j$ for iid nonnegative integer gaps with law $\pi$ and $\pi_0<1$. All arrivals at time $n$ precede draw $n+1$. Write $N_n=\#\{i\ge1:T_i\le n\}$, $W_n$ for the white count after $n$ draws, and $$\mu=E\tau\in(0,\infty],\quad
 \eta=(1+\mu)^{-1},\quad \beta=1-\eta,\quad
 F(x)=E x^\tau,\quad \phi(x)=xF(x).$$ Use $\eta=0$ when $\mu=\infty$.



**Theorem 1**. *The ratio $W_n/n^\beta$ converges almost surely to a finite $Z$. For finite $\mu$, $Z>0$ almost surely exactly if $E[\tau\log(1+\tau)]<\infty$. For infinite $\mu$, $Z>0$ almost surely exactly if $$\int_0^1\frac{dx}{1-F(x)}<\infty.$$ In the remaining cases $Z=0$ almost surely. Under the original moment hypotheses of Theorem 1.2 in (Peköz, Röllin, and Ross 2019), convergence also holds in each corresponding $L^k$; in the infinite-mean case it holds in every finite $L^k$.*



For the nondegenerate cases define $$J(x)=\int_0^x\frac{\phi(u)}{u(1-\phi(u))}\,du,\quad
 C=\lim_{x\uparrow1}[J(x)+\eta\log(1-x)],\qquad
 R(x)=x\exp(J(x)-C).$$ The limit defining $C$ is finite, and $R$ is strictly increasing on $(0,1)$.



**Theorem 2**. *Let $U$ denote the limit for initial counts $(1,c-1)$ with the same immigration law. Then $Z\overset{d}=BU$ for independent $B\sim\operatorname{Beta}(w,b-1)$ (take $B=1$ if $b=1$). If $\eta=0$, $U\overset{d}=R(V)$ where $V\sim\operatorname{Beta}(c-1,1)$. If $\eta>0$, $$E\exp(-tU^{1/\eta})=
 [R^{-1}(\beta^\beta t^{-\eta})]^{c-1},\qquad t>0.$$ These formulas determine the law from the immigration probability generating function and give explicit scalar integrals for the limiting moments.*



# Almost-sure normalization

Reveal the arrival schedule at time zero. The white count has conditional multiplier $$A_n=\prod_{j=0}^{n-1}\left(1+\frac1{c+j+N_j}\right);
 \qquad M_n= W_n/A_n$$ is a nonnegative martingale and converges almost surely to a finite limit.

At the $i$th arrival put $S_i=c+T_i+i$, $X_i=W_{T_i}$, with $(S_0,X_0)=(c,w)$ before any initial insertions. Even for zero gaps, an ordinary block of $\tau_i$ draws followed by one insertion gives multiplier $(S_i-1)/S_{i-1}$. Thus $$A_{T_i}=\frac{S_i}{c}\prod_{j=1}^i(1-1/S_j).$$ For finite $\mu$, write $\Delta_i=T_i-\mu i$. By the strong law and summability of $S_i^{-2}$, $\log A_{T_i}-\beta\log T_i$ differs by a convergent finite sequence from the negative of the partial sum of $$\frac1{T_i+i}-\frac{\eta}{i}
 =-\frac{\eta^2\Delta_i}{i^2}
   +\frac{\eta^2\Delta_i^2}{i^2(T_i+i)}.$$ Truncate the gaps at their respective indices. The centered truncated series $$\sum_j\frac{\tau_j1_{\tau_j\le j}-E[\tau_j1_{\tau_j\le j}]}{j}$$ converges almost surely, since its variance sum is bounded by $$\sum_j E[\tau^2 1_{\tau\le j}]/j^2<\infty,$$ using $E\tau<\infty$. The omitted large gaps occur finitely often by Borel–Cantelli. Hence $\sum_j(\tau_j-\mu)/j$ converges if $\sum_j E[\tau1_{\tau>j}]/j<\infty$, and tends to $-\infty$ otherwise. The latter deterministic sum is finite precisely when $E[\tau\log(1+\tau)]<\infty$. Summation in reverse order, with $\sum_{i\ge j}i^{-2}=j^{-1}+O(j^{-2})$ and boundary term $\Delta_n\sum_{i>n}i^{-2}\to0$, gives the same alternatives for $\sum_i\Delta_i/i^2$.

In the finite-log case the quadratic remainder is summable. Indeed the centered truncated partial sums have variance sum weighted by $i^{-3}$ finite by the same interchange of sums. Their deterministic bias $B_i=\sum_{j\le i}E[\tau1_{\tau>j}]$ satisfies $\sum_i B_i/i^2<\infty$ and $B_i\le\mu i$, so $\sum_i B_i^2/i^3<\infty$. The omitted large terms give an eventually fixed finite random sum. The inequality $(a+b+d)^2\le3(a^2+b^2+d^2)$ proves summability of the remainder. If the log moment is infinite, the first sum of reciprocal differences diverges to $+\infty$ and the remainder is nonnegative. We obtain $A_{T_i}/T_i^\beta$ converging to a positive finite limit in the first case, and to zero in the second. Since $T_{i+1}/T_i\to1$ and $A_n$ is increasing, the corresponding full-time convergence holds.

For infinite $\mu$, the truncated strong law gives $N_n/n\to0$. Expanding the logarithm of $A_n$, its difference from $\log n$ is a convergent correction minus $\sum_{1\le j<n}N_j/[j(j+N_j)]$. Convergence of the latter sum is equivalent to $\sum_jN_j/j^2<\infty$, and, by summing over arrivals, to $\sum_i (1+T_i)^{-1}<\infty$. The expectation of this final sum (including $i=0$) is the integral in Theorem 1, by Tonelli. If it diverges, the partial sums $B_m=\sum_{i=0}^m(1+T_i)^{-1}$ satisfy $E B_m^2\le E B_m+2(E B_m)^2$, using independent increments and $(1+T_j)^{-1}\le(1+T_j-T_i)^{-1}$ for $i<j$. Paley–Zygmund gives positive probability of divergence, and the tail zero-one law gives probability one, since finitely many gap changes shift all later $T_i$ by a constant. Thus $A_n/n$ has positive finite limit precisely under the integral condition. In both mean regimes $W_n/n^\beta=M_n A_n/n^\beta$ has the asserted finite limit and vanishes in the degenerate cases. Positivity in the other cases will follow from the moment calculation below.

# Renewal martingales and explicit moments

For finite mean let $a(x)=(1-\phi(x))/(1-x)=E\sum_{j=0}^{\tau}x^j$, increasing to $m=1+\mu$. Then $$J'(x)-\frac{\eta}{1-x}
 =\frac{F(x)/a(x)-1/m}{1-x}.$$ Replacing $F(x)$ by $1$ has bounded error near one. Integrability of the remaining term is equivalent to finiteness of $\int_0^1(m-a(x))/(1-x)\,dx=E\sum_{j=1}^{\tau}H_j$ where $H_j$ are harmonic numbers, i.e. the log moment condition. For infinite mean, $1-\phi(x)\sim1-F(x)$ near one, and the integral condition gives finiteness of $J(1)$. Thus $C$ is finite in both nondegenerate regimes.

For $0<k<1/\eta$ (all $k>0$ for $\eta=0$), set $$G_k(x)=x^k e^{kJ(x)},\qquad
 I_k(n)=\int_0^1 x^{n-1}G_k(x)\,dx,\qquad
 h_k(s)=\frac{\Gamma(s)}{\Gamma(s+k-1)}I_k(s-1).$$ Since $x(1-\phi)G'_k=kG_k$, integrate the derivative of $x^n(1-\phi)G_k$ to obtain $$(n+k)I_k(n)=E[(n+\tau+1)I_k(n+\tau+1)].$$ Both boundary terms vanish: near zero $G_k\sim x^k$, while near one $G_k\sim e^{kC}(1-x)^{-\eta k}$ and $\eta k<1$ (bounded $G_k$ for infinite mean). The differentiated generating-function terms are integrable: at finite mean $\phi'$ is bounded, and at infinite mean $G_k$ is bounded and $\phi'$ integrable. Nonnegative Tonelli gives the recurrence.

For the rising factorial $(x)_k=\Gamma(x+k)/\Gamma(x)$, one ordinary draw multiplies its conditional expectation by $1+k/S$ at total count $S$. After $\tau$ draws the multiplier is $(s+\tau)_k/(s)_k$. The preceding recurrence implies $$E[(s+\tau)_k h_k(s+\tau+1)]=(s)_k h_k(s).$$ Consequently $(X_i)_k h_k(S_i)$ is an exact positive martingale in the filtration of draws and arrivals (without revealing future gaps). The usual beta integral asymptotic, or a split near one and comparison with $(1-x)^{-\eta k}$, gives $$I_k(n)\sim e^{kC}\Gamma(1-\eta k)n^{\eta k-1},\qquad
 h_k(s)\sim e^{kC}\Gamma(1-\eta k)s^{-\beta k}.$$ Choose $k'>k$ with $\eta k'<1$. Gamma-ratio comparability on integers $x\ge1,s\ge2$ shows that the $k'/k$ power of the martingale is bounded by a fixed multiple of the $k'$ martingale. Hence uniform integrability follows from its constant expectation.

Since $S_i/T_i\to\beta^{-1}$ and $X_i/T_i^\beta\to Z$ almost surely, the martingale limit is $e^{kC}\Gamma(1-\eta k)\beta^{\beta k} Z^k$. This also holds when $Z=0$ by the gamma-ratio bound. Taking expectations and inserting the initial value yields $$\label{eq:mellin}
 E Z^k =\frac{(w)_k}{(c-1)_k}\;\frac{\beta^{-\beta k}E R(V)^k}{\Gamma(1-\eta k)},
 \qquad V\sim\operatorname{Beta}(c-1,1).$$ Let $k\downarrow0$. Domination by one plus a fixed admissible positive power on both sides shows $P(Z>0)=1$. This completes the almost-sure assertion of Theorem 1.

Under the finite-mean hypotheses of the original Theorem 1.2, Lemma 4.4 of (Peköz, Röllin, and Ross 2019) provides a bound with one extra moment for the original range $1\le k<(p/2-1)(\mu+1)-1$ when $E\tau^p<\infty$. Thus the almost-sure limit is attained in $L^k$ and the original moments equal $E Z^k$. At infinite mean $W_n\le n+w$ gives convergence in every finite $L^k$. We use their moment lemma here and do not claim the sharp finite-mean $L^p$ region under weaker tails.

# The inverse law

The small positive Mellin moments in <a href="#eq:mellin" data-reference-type="eqref" data-reference="eq:mellin">[eq:mellin]</a> determine the law of a positive variable: exponentially tilting its logarithm at an interior exponent gives an ordinary moment generating function on a neighborhood of zero. The beta factor follows from these moments, as does $U\overset{d}=R(V)$ for $\eta=0$.

For $\eta>0$, take an independent exponential variable $E$ of mean one. Since $E E^{-\eta k}=\Gamma(1-\eta k)$, the same Mellin uniqueness gives $\beta^\beta U E^{-\eta}\overset{d}=R(V)$. Here $R$ increases from zero to infinity, since $(\log R)'=1/[x(1-\phi(x))]$ and $R(x)\sim(1-x)^{-\eta}$. Comparing distribution functions proves the stated Laplace transform.

For completeness let $Y=U^{1/\eta}$ and $L(t)=E e^{-tY}$, given explicitly above. For any original integer moment $k$ put $r=\eta k$. If $r$ is an integer then $E Y^r=(-1)^r L^{(r)}(0+)$. Otherwise put $j=\lfloor r\rfloor$, $a=r-j\in(0,1)$. Tonelli applied to the standard fractional-power integral gives $$E Y^r=\frac{a}{\Gamma(1-a)}\int_0^\infty
 t^{-1-a}(-1)^j[L^{(j)}(0+)-L^{(j)}(t)]\,dt.$$ Multiplying by $(w)_k/(c-1)_k$ gives $m_k$. If $\eta=0$, all moments follow directly from the beta integral in <a href="#eq:mellin" data-reference-type="eqref" data-reference="eq:mellin">[eq:mellin]</a>. These are scalar formulas only in the input generating function and parameters, not in unknown UL moments.

# Positive geometric immigration

If $\Pr(\tau=j)=q(1-q)^{j-1}$ for $j\ge1$, then $\eta=q/(1+q)$, $\beta=1/(1+q)$ and direct integration gives $$\phi(x)=\frac{q x^2}{1-(1-q)x},\qquad
 J(x)=-\eta\log(1-x)-\beta\log(1+qx).$$ Writing $\ell(t)=R^{-1}(\beta^\beta t^{-\eta})$, we obtain the explicit inverse relation $$t^q(1+q)^2\ell(t)^{1+q}
 =(1-\ell(t))^q(1+q\ell(t)),
 \qquad E e^{-t U^{(1+q)/q}}=\ell(t)^{c-1}.$$ There is exactly one root in $(0,1)$ for $t>0$ by monotonicity of $R$. At $q=1$ this reduces to $(1+4t)^{-(c-1)/2}$, consistent with the known deterministic-gap urn law. The beta factor handles all initial black counts. This answers the geometric question without assuming any undiscovered fixed-point uniqueness.

# AI Usage

An OpenAI Dot research agent developed the renewal martingales, sharp normalization criterion, and inverse transform, and checked the original question versions. OpenAI Dot prepared the note.

# AI Reviewers

A separate coordinating OpenAI Dot review checked the conditional and renewal martingales, normalization dichotomy, uniform integrability, moment formula, inverse transform and original problem scopes. This is AI review, not human peer review or formal verification.





Peköz, Erol A., Adrian Röllin, and Nathan Ross. 2016. “Pólya Urns with Immigration at Random Times.” <https://arxiv.org/abs/1607.03211v1>.





———. 2019. “Pólya Urns with Immigration at Random Times.” *Bernoulli* 25 (1). <https://doi.org/10.3150/17-BEJ983>.




