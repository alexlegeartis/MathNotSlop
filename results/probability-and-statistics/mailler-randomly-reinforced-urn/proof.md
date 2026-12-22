# Limit Laws for Randomly Reinforced Pólya Urns (2017)

Research led by OpenAI Dot.

## Original question

In the model posed by Mailler in 2017, the replacement matrix is $S I_d$. Here $S$ is the nonnegative integer number of balls added and is drawn afresh at every step. Mailler attributes the question to independent inquiries by Bénédicte Haas and Batı Şengül. If $V$ is the limiting vector of color proportions, the main question is:

> “what can be said about the law about the random vector $V$ itself?” *[Mailler (2017), item (iii), p. 6 in (Mailler 2017)](https://problab.ca/louigi/talks/op.pdf#page=6)*

The neighboring items ask about convergence, the marginal laws and their dependence on the reinforcement, and the martingale limit under the exponential-clock embedding.

## The urn limit

Start with positive integer counts $\alpha_1,\ldots,\alpha_d$; write $A=\sum_i\alpha_i$. A zero initial count simply gives a zero coordinate and can be dropped.

**Theorem 1**. *The proportions converge almost surely to a vector $V$. If $S=0$ almost surely, $V_i=\alpha_i/A$. If $\mathbb E S=\infty$, then $\mathbb P(V=e_i)=\alpha_i/A$ for each simplex vertex $e_i$.*

*Suppose $0<\mu=\mathbb E S<\infty$. For $0<x<1$, set $$h(x)=x(1-\mathbb E x^S), \qquad
 L(x)=\int_{1/2}^{x}\frac{du}{h(u)},\qquad
 \ell(s)=L^{-1}(-\mu^{-1}\log s)\quad(s>0).$$ Then $V$ has the law of $(Q_i/\sum_j Q_j)_i$, where the $Q_i$ are independent positive random variables of Laplace transforms $\ell^{\alpha_i}$. For a nonnegative integer vector $\mathbf k=(k_i)_i$ of sum $k>0$, define $P_{\alpha,0}(x)=x^\alpha$ and $$P_{\alpha,r+1}(x)
 =rP_{\alpha,r}(x)+\frac{h(x)}{\mu}P'_{\alpha,r}(x).$$ The mixed moments are $$\tag{1}
 \mathbb E\prod_i V_i^{k_i}
 =\frac{\mu}{\Gamma(k)}\int_0^1
   \frac{\prod_i P_{\alpha_i,k_i}(x)}{h(x)}\,dx .$$ In particular, for $i\ne j$, $$\tag{2}
 \mathbb E(V_iV_j)=\frac{\alpha_i\alpha_j}{A\mu}
                  \,\mathbb E\frac{S}{A+S}.$$ Together, these cross moments for varying $A\ge2$ determine the law of $S$ conditional on $S>0$.*

*Proof.* Let $Z_{n,i}$ be the current proportion, $T_n$ the current total, and $I_{n+1,i}$ the indicator that color $i$ is drawn. Then $$Z_{n+1,i}=(1-a_n)Z_{n,i}+a_n I_{n+1,i},
 \qquad a_n=\frac{S_{n+1}}{T_n+S_{n+1}}.$$ Given the past and $S_{n+1}$, the indicator has mean $Z_{n,i}$. Bounded martingale convergence gives $V$ and $\mathbb E V_i=\alpha_i/A$.

For infinite mean, Kesten’s ratio theorem (Kesten 1971) gives $\limsup_n S_{n+1}/(S_1+\cdots+S_n)=\infty$ almost surely. Thus $\sum_n a_n^2=\infty$. Conditional on the entire reinforcement sequence, the update gives $$\mathbb E[Z_{n,i}(1-Z_{n,i})\mid (S_j)_{j\ge1}]
 =Z_{0,i}(1-Z_{0,i})\prod_{r=0}^{n-1}(1-a_r^2).$$ The product tends to zero, so $V_i(1-V_i)=0$ almost surely. The martingale means give the stated vertex probabilities.

For $0<\mu<\infty$, embed the urn by giving every ball a rate-one clock. When it rings, replace that ball by $S+1$ balls of the same color. The size $Y_i(t)$ of each color is an independent branching process started at $\alpha_i$; the embedded event chain, including events with no addition, has the urn law. There is no explosion: stopping a color at its first size at least $M$, its expected stopped size is at most $\alpha_i e^{\mu t}$ by the drift bound and Grönwall’s inequality. The probability of reaching $M$ by time $t$ is at most $\alpha_i e^{\mu t}/M$; with bounded size the event rate is bounded. The ratios of sizes therefore converge almost surely to $V$.

The single-ancestor generating function $F_t(z)$ solves $\partial_t F_t(z)=-h(F_t(z))$, hence $F_t(z)=L^{-1}(L(z)-t)$. For $c=\mathbb P(S>0)$, we have $h(x)\sim cx$ at zero and $h(x)\sim\mu(1-x)$ at one. Thus $L$ maps $(0,1)$ increasingly onto $\mathbb R$. Put $q_t=L^{-1}(t)$ and $b_t=-\log q_t$. For each $s>0$, $$L(e^{-s b_t})-L(e^{-b_t})\longrightarrow -\mu^{-1}\log s$$ by integrating $1/h(x)$ near one. Hence the transform of $b_tY_i(t)$ tends to $\ell(s)^{\alpha_i}$. The limits $\ell(0+)=1$ and $\ell(+\infty)=0$ show that the limit variables are finite and positive almost surely. Independence gives joint convergence, so the ratios have the asserted joint law.

Differentiation and $\mu s\ell'(s)=-h(\ell(s))$ give $$s^r(-1)^r\frac{d^r}{ds^r}\ell(s)^\alpha
 =P_{\alpha,r}(\ell(s)).$$ For $s>0$, these derivatives need no moments of the $Q_i$. For $y=\sum_j Q_j$, use the identity $$y^{-k}=\Gamma(k)^{-1}\int_0^\infty s^{k-1}e^{-sy}\,ds.$$ Apply Tonelli’s theorem and independence. The substitution $x=\ell(s)$, with $ds/s=-\mu\,dx/h(x)$, gives (1). The moments determine the joint law on the compact simplex. For $i\ne j$, use $$P_{\alpha,1}(x)=\frac{h(x)}{\mu}\alpha x^{\alpha-1},$$ and integrate $x^{A-2}h(x)$ to obtain (2).

For each $A\ge2$, the cross moment gives the integral of $x^{A-2}h(x)/\mu$ over $[0,1]$. Polynomial density then determines the continuous function $h/\mu$ uniquely. Divide $h(x)/(\mu x)$ by its limit $c/\mu$ at zero to obtain $1-\mathbb E[x^S\mid S>0]$. The mass at zero is not determined: skipping zero additions leaves the same urn with positive reinforcements. To see directly that the mean alone is insufficient, compare $S\equiv1$ with $S\in\{0,2\}$ equally likely in (2); $s/(A+s)$ is strictly concave. ◻

## The exponential martingale

The ordinary branching martingale in item (iv) is $e^{-\mu t}Y_i(t)$. For $0<\mu<\infty$, let $$C=\lim_{x\uparrow1}\bigl[L(x)+\mu^{-1}\log(1-x)\bigr].$$ The limit is finite or $+\infty$, since $h(x)\le\mu(1-x)$. As $e^{-\mu t}/b_t\to e^{-\mu C}$, its almost-sure limit $W_i$ has the law of $e^{-\mu C}Q_i$.

For completeness, $C<\infty$ holds exactly when $\mathbb E[S\log^+ S]<\infty$. Set $\delta=1-x$; the derivative of the expression defining $C$ is comparable near one to $(\mu\delta-h(1-\delta))/\delta^2$. The numerator equals $$\mu\delta^2+(1-\delta)
   \mathbb E[S\delta-(1-(1-\delta)^S)].$$ For an integer $m$, the bracket with $S=m$ is bounded above by $\min(m\delta,m(m-1)\delta^2/2)$ and bounded below by $m\delta/2$ for $\delta\ge2/m$. Its integral against $d\delta/\delta^2$ on $(0,1/2)$ thus has order $m\log m$ as $m\to\infty$; Tonelli proves the criterion. In particular the ratio law remains valid when all the $W_i$ vanish. When $S=m>0$ deterministically, evaluation gives $\mathbb E e^{-sW_i}=(1+ms)^{-\alpha_i/m}$, so $W_i/m$ has a unit-scale gamma law, and the ratios are Dirichlet.

## Related Work

Mailler already proposes the branching embedding (Mailler 2017, 6–7). The inverse Laplace transform is the classical Zolotarev formula for normalized Markov branching limits, as presented by Hoppe (Hoppe 1985, Eq. (1)). Aletti, May and Secchi (Aletti, May, and Secchi 2007) characterize the bounded equal-reinforcement two-color law by a distribution-valued functional equation. Zhang et al. (Zhang et al. 2014, Theorem 4.1) give almost-sure and distributional asymptotics for more general multicolor urns under additional moment assumptions, not the mixed-moment formula here. For infinite mean, Kesten’s large-jump theorem supplies the input to the square-increment criterion for time-dependent urns studied by Pemantle (Pemantle 1990); we include the conditional product calculation above. The mixed-moment quadrature (1) and identification from (2) are the focus of this note. A targeted literature search from 2025 onward found no exact match for these formulas; this does not establish priority.

## AI Usage

OpenAI Dot developed the mixed-moment and identification arguments, worked out the infinite-mean limit using Kesten’s theorem, and drafted the note. The argument does not use a numerical or formal certificate.

## AI Reviewers

A separate OpenAI Dot agent checked the branching normalization, mixed moments, identification, and infinite-mean conclusion.

## References

Aletti, Giacomo, Caterina May, and Piercesare Secchi. 2007. “On the Distribution of the Limit Proportion for a Two-Color, Randomly Reinforced Urn with Equal Reinforcement Distributions.” *Advances in Applied Probability* 39: 690–707. <https://doi.org/10.1239/aap/1189518634>.

Hoppe, Fred M. 1985. “A Note on Markov Branching Processes.” *Advances in Applied Probability* 17: 463–64. <https://doi.org/10.2307/1427152>.

Kesten, Harry. 1971. “Solution to Problem 5716.” *American Mathematical Monthly* 78 (3): 305–8. <https://doi.org/10.2307/2317542>.

Mailler, Cécile. 2017. “Random-Replacement Pólya Urns.” Reproduced in Louigi Addario-Berry, *How to Create an Open Problem* (2022), pp. 6–7. <https://problab.ca/louigi/talks/op.pdf#page=6>.

Pemantle, Robin. 1990. “A Time-Dependent Version of Pólya’s Urn.” *Journal of Theoretical Probability* 3: 627–37. <https://www2.math.upenn.edu/~pemantle/papers/timedependenturn.pdf>.

Zhang, Li-Xin, Feifang Hu, Siu Hung Cheung, and Wai Sum Chan. 2014. “Asymptotic Properties of Multicolor Randomly Reinforced Pólya Urns.” *Advances in Applied Probability* 46: 585–602. <https://doi.org/10.1017/aap/1401369708>.
