# The question

On $[0,1]$ set $D(f,u)=\int_0^1 f\,du-(u(1)-u(0))\int_0^1f$. Dragomir (Dragomir 2009, Remark 1, p. 666) asked about best constants when $u$ is Lipschitz and $f$ has bounded variation, a Hölder modulus, or a bounded derivative norm:

> It is an open question whether or not the multiplicative constants … in the inequalities (2.7)–(2.10) are the best possible.

We keep the integrator’s net change fixed; the original worst case follows by maximizing over it.

# Two sharp envelopes



**Theorem 1**. *Take absolutely continuous $u$ with $|u'|\le1$ and $u(1)-u(0)=1-2a$, where $0\le a\le1$. The supremum over all such $u$ and the indicated integrands is $$\begin{aligned}
 \sup_{|f(y)-f(x)|\le\omega(|y-x|)} |D(f,u)|&=2a(1-a)\int_0^1\omega(t)\,dt,\\
 \sup_{\|f'\|_p\le1} |D(f,u)|&=\frac{2a(1-a)}{(q+1)^{1/q}},\qquad \frac1p+\frac1q=1 .
\end{aligned}$$ Here $\omega$ is continuous, nondecreasing and concave with $\omega(0)=0$; in the second line $f$ is absolutely continuous, $1\le p\le\infty$ and the denominator is $1$ at $q=\infty$. The latter endpoint also gives the supremum for all $f$ of variation at most $1$.*





*Proof.* The cases $a=0,1$ are immediate. For $0<a<1$, let $F$ be the increasing rearrangement of $f$, with endpoint values $\min f,\max f$. It has the same modulus: if $0\le s<t\le1$ and $A=F(s)<B=F(t)$, the set where $A<f<B$ has length at most $t-s$, by the quantile inequalities. Join a point with value $A$ to one with value $B$ and start at its last visit to $A$ before its first visit to $B$. The intervening open interval lies in $\{A<f<B\}$. Thus $B-A\le\omega(t-s)$, even if a level has positive measure.

The weight $(u'+1)/2$ is between zero and one and has integral $1-a$. Its integral against $f$ is at most $\int_a^1 F$: assign the weight first to the largest values, splitting a level set if necessary. Subtracting the mean, we obtain $$D(f,u)\le 2a(1-a)\int_0^1
 [F(a+(1-a)t)-F(a(1-t))]\,dt.$$ The two arguments differ by $t$. This proves the first bound; apply it to $-f$ as well. Choose $u'=-1$ before $a$ and $u'=1$ after $a$. The extremal increasing $f$ is $$f(x)=
 \begin{cases}-a\,\omega((a-x)/a),&x\le a,\\
 (1-a)\,\omega((x-a)/(1-a)),&x\ge a .
 \end{cases}$$ On each side subadditivity and $c\omega(h/c)\le\omega(h)$, for $0<c\le1$ and $h/c\le1$, give the modulus. Across the switch it follows by concavity with weights $a,1-a$. Every paired difference above equals $\omega(t)$.

For the other formula set $G(x)=u(x)-u(0)-(1-2a)x$. It vanishes at both ends and has slopes in $[-2(1-a),2a]$. On each component of $\{G\ne0\}$, of length $d$, $|G|$ lies below a tent of height $2a(1-a)d$, by the slope bounds from the two ends. For $q<\infty$ the tent contributes at most $[2a(1-a)]^q d^{q+1}/(q+1)$ to $\int |G|^q$. Sum using $\sum d^{q+1}\le1$; for $q=\infty$ use the height directly. Integration by parts gives $D(f,u)=-\int f'G$; Hölder gives the bound. The same switched $u'$ makes $-G$ the full tent. For $1<p<\infty$ take $f'$ proportional to $|G|^{q-1}$, normalized in $L^p$; at $p=\infty$ use $f'=1$, and at $p=1$ concentrate a unit mass near $a$. For bounded variation, $|D|\le\|G\|_\infty\operatorname{Var} f$, with equality for a unit jump at $a$. ◻



# Consequences for the original estimates

The drift factor is maximized at $a=\tfrac12$. In (Dragomir 2009, Remark 1), the sharp dimensionless coefficients multiplying the indicated normalizations, restored to any interval $[c,d]$ by scaling, are as follows: $$\begin{array}{c|c|c}
\text{display}&\text{normalization, with }L=\operatorname{Lip}(u)&\text{best coefficient}\\ \hline
(2.7)& L(d-c)\operatorname{Var}f&1/2\\
(2.9)& LH(d-c)^{r+1},\quad |f(y)-f(x)|\le H|y-x|^r&1/[2(r+1)]\\
(2.10)& L(d-c)^{1+1/q}\|f'\|_p&1/[2(q+1)^{1/q}]
\end{array}$$ Thus none of the proposed constants is sharp. For the other explicitly posed secant question (Dragomir 2009, Remark 6), let $K(t)=t(1-t)$ and $u=-Kv$ on $[0,1]$. Then the difference of the right and left secant slopes of $u$ at $t$ equals $v(t)$, and $D(f,u)=\int Kv\,df$ whenever these integrals exist. In (3.8) and every row of (3.10), take $v=1$ and let $f$ have one unit jump at $1/2$. In (3.9), take $f(t)=t$: the optimal constants are precisely $\|K\|_q$, namely $1/6$, $B(q+1,q+1)^{1/q}$ and $1/4$ at $q=1$, $1<q<\infty$, and $q=\infty$, respectively. Use $v=1$, $v=K^{q-1}$, or a continuous approximation to a point mass at $1/2$, as appropriate. All proposed coefficients in Remark 6 are sharp.

# Related work and scope

The earlier approximations are due to Cerone and Dragomir (Cerone and Dragomir 2006). Pairing opposite sides of a single crossing for a concave modulus is the classical Korneichuk–Stechkin principle (Babenko, Babenko, and Kovalenko 2020); the rearrangement here also optimizes the integrator subject to its net change. The optimized Sobolev row is related by reflection to sharp generalized Wirtinger inequalities (Croce and Dacorogna 2003); we do not claim a new unrestricted Wirtinger inequality.

Four other remarks are already resolvable from earlier results, not independent discoveries. In Remarks 3, 5 and 8 the answer is $1/8$, rather than $1/6$, by the bounded/Lipschitz Ostrowski inequality (Ostrowski 1970), taking the range of $u'$ (bounded by its variation when relevant). The same witness $f(t)=t$, $u(t)=(t-\tfrac12)_+$ works in all three, by smoothing $u'$ where differentiability is required. In Remark 4 all coefficients are sharp by the endpoint Ostrowski estimate: concentrate $du$ at zero, reducing the functional to $f(0)-\int f$. The functions $f(t)=t^r$, Hölder duality with kernel $1-t$, and a continuous unit ramp near zero give the required lower bounds for the Hölder, derivative and variation classes respectively.

# AI Usage

OpenAI Dot developed the prescribed-drift envelopes and their extremizers, matched them to Dragomir’s original displays and examined the prior endpoint and bounded-slope results.

# AI Reviewers

A separate OpenAI Dot review checked the quantile modulus, the asymmetric coupling, the excursion estimates, the coefficients in Remark 1 and the secant transform in Remark 6. No human or proof-assistant verification is claimed.





Babenko, Vladyslav, Vira Babenko, and Oleg Kovalenko. 2020. “Korneichuk–Stechkin Lemma, Ostrowski and Landau Inequalities, and Optimal Recovery Problems for $L$-Space Valued Functions.” <https://arxiv.org/abs/2006.14581>.





Cerone, P., and S. S. Dragomir. 2006. “Approximation of the Stieltjes Integral and Applications in Numerical Integration.” *Applications of Mathematics* 51: 37–47. <https://doi.org/10.1007/s10492-006-0003-0>.





Croce, G., and B. Dacorogna. 2003. “On a Generalized Wirtinger Inequality.” *Discrete and Continuous Dynamical Systems* 9: 1329–41. <https://doi.org/10.3934/dcds.2003.9.1329>.





Dragomir, S. S. 2009. “Accurate Approximations for the Riemann–Stieltjes Integral via Theory of Inequalities.” *Journal of Mathematical Inequalities* 3: 663–81.





Ostrowski, A. M. 1970. “On an Integral Inequality.” *Aequationes Mathematicae* 4: 358–73.




