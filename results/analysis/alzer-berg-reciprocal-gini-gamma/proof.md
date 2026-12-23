# The question and answer

In (Alzer and Berg 2006), Eq. (3.15) and the remark following Theorem 3.6, the authors ask for the parameters $a,b\in\mathbb R$ for which $1/P_{a,b}(u,v;x)$ is completely monotone for all $0<u<v$. Here $$P_{a,b}(u,v;x)=\frac{\Gamma(x+u)}{\Gamma(x+v)}
             \exp\{(v-u)\psi(x+G_{a,b}(u,v))\},$$ where $\psi$ is the digamma function and $G_{a,b}$ is the Gini mean, defined by continuous extension for equal parameters. For distinct positive inputs every finite-parameter Gini mean lies strictly between them: this follows by the mean-value theorem applied to $\log(u^t+v^t)$, whose derivative is a strict weighted average of $\log u,\log v$.



**Theorem 1**. *Fix $0<u<v$, and for $c\ge0$ put $$Q_c(x)=\frac{\Gamma(x+v)}{\Gamma(x+u)}
                  e^{-(v-u)\psi(x+c)}.$$ Then $Q_c$ is completely monotone on $(0,\infty)$ if and only if $c\le u$. If $c>u$, at every $x_0>0$ some integer $n\ge0$ satisfies $(-1)^nQ_c^{(n)}(x_0)<0$. Thus the set of requested Gini-mean parameters is empty.*



# Proof

If $c>u$, the holomorphic extension $$Q_c(z)=\Gamma(z+v)\frac{1}{\Gamma(z+u)}
               \exp\{-(v-u)\psi(z+c)\}$$ is holomorphic in the half-plane $\operatorname{Re} z>-\min(v,c)$, including $z=-u$. At that point the reciprocal gamma factor vanishes and both remaining factors are finite and nonzero. Its Taylor series about any $x_0>0$ therefore converges at $-u$. Were all alternating derivatives nonnegative at $x_0$, we would obtain $$0=Q_c(-u)=\sum_{n=0}^\infty
    \frac{(-1)^n Q_c^{(n)}(x_0)}{n!}(x_0+u)^n
       \ge Q_c(x_0)>0,$$ a contradiction. This also proves the stronger pointwise derivative-sign obstruction.

If $0\le c\le u$, let $\ell(x)=\log Q_c(x)$. Using the fundamental theorem of calculus, $$-\ell'(x)=\int_u^v[\psi'(x+c)-\psi'(x+t)]\,dt.$$ The standard trigamma representation expresses the integrand as a Laplace transform of $$\frac{s(e^{-cs}-e^{-ts})}{1-e^{-s}}\ge0,\quad s>0.$$ Thus $-\ell'$ is completely monotone. This implies complete monotonicity of $Q_c=e^\ell$: successively differentiating $e^\ell$ expresses $(-1)^n(e^\ell)^{(n)}/e^\ell$ as a polynomial with nonnegative coefficients in $-\ell',\ell'',-\ell''',\ldots$ (or use closure of log-completely monotone functions). This proves sufficiency. $\square$

# The direct family

For completeness, the corresponding direct function $P_c=1/Q_c$ is completely monotone exactly when $c\ge (u+v)/2$. Indeed its negative logarithmic derivative has Laplace kernel $$\frac{s}{1-e^{-s}}
  \left[\int_u^v e^{-st}\,dt-(v-u)e^{-sc}\right].$$ For $c\ge (u+v)/2$ this is nonnegative by Jensen’s inequality, as in the original direct-family argument of (Alzer and Berg 2006). Conversely for $c<(u+v)/2$, the asymptotic expansion $\psi(x+t)=\log x+(t-1/2)/x+O(x^{-2})$ gives $$\log P_c(x)=\frac{(v-u)(c-(u+v)/2)}{x}+O(x^{-2})<0$$ for large $x$. Since $P_c\to1$, this contradicts monotonic decrease. In particular, for shifts strictly between $u$ and the arithmetic midpoint neither function is completely monotone.

# Scope

The defining special functions and logarithmic complete monotonicity arguments follow standard theory and the original paper. The new answer is the simple analytic impossibility for every Gini shift and the exact reciprocal threshold for arbitrary nonnegative shifts; no claim is made about the different problem in Alzer–Berg’s first paper. The original related direct family and prior gamma-ratio inequalities are credited. Targeted literature, the current catalogue and Left to Solve found no matching previous exact resolution; novelty is provisional.

# AI Usage

An OpenAI research agent found the negative-shift zero obstruction and exact threshold. OpenAI Dot prepared the note.

# AI Reviewers

An independent coordinating OpenAI Dot review checked the primary problem and holomorphic and Laplace-transform arguments. No proof-assistant verification is claimed.





Alzer, Horst, and Christian Berg. 2006. “Some Classes of Completely Monotonic Functions, II.” *The Ramanujan Journal* 11: 225–48. <https://doi.org/10.1007/s11139-006-6510-5>.




