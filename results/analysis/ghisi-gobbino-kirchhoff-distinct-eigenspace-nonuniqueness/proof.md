::: slopquestion
Does nonuniqueness under the hypotheses of Theorem 3.1, except for condition (3.2), imply that the two initial vectors are eigenvectors of the same eigenvalue?
:::

# A departure formula

Let $A$ be a positive real symmetric matrix and $v''+Av=0$. For an integer $k\ge1$, let $u''+(1+t^k)Au=0$ with the same initial data $(u_0,u_1)$. Both solutions are analytic. Subtracting the equations and comparing Taylor coefficients gives $$u-v=-\frac{Au_0}{(k+1)(k+2)}t^{k+2}+O(t^{k+3}).$$ Writing $S_z(t)=\langle Az(t),z(t)\rangle$, we have $$\begin{aligned}
 S_u-S_v&=-\frac{2\|Au_0\|^2}{(k+1)(k+2)}t^{k+2}+O(t^{k+3}),\\
 S_u'-S_v'&=-\frac{2\|Au_0\|^2}{k+1}t^{k+1}+O(t^{k+2}).
\end{aligned}$$ In particular the solutions differ for small positive times if $Au_0\ne0$.

# A two-dimensional example

Take $A=\operatorname{diag}(4,1)$, $u_0=(1,0)$, $u_1=(0,4)$, and $k=1$. Then $v=(\cos(2t),4\sin t)$ and $S_v=4+16\sin^4 t$. The departure formula gives $$S_u=4-\tfrac{16}{3}t^3+O(t^4),\qquad S_u'=-16t^2+O(t^3).$$ On a short interval $[0,T]$, we have $S_u>0$, $-S_u'\ge8t^2$, and $S_v\ge4$. Define the positive function $$m(s)=\begin{cases}
 1,&s\ge4,\\
 1+S_u^{-1}(s),&S_u(T)\le s\le4,\\
 1+T,&0\le s\le S_u(T).
 \end{cases}$$ The strictly decreasing inverse exists. For $0\le \tau<t\le T$, $$S_u(\tau)-S_u(t)\ge\tfrac83(t^3-\tau^3)\ge\tfrac83(t-\tau)^3.$$ Thus $m$ is globally $1/3$-Hölder, since constant extension amounts to composition with projection onto the middle interval. By construction $m(S_v)=1$ and $m(S_u)=1+t$; both $v,u$ solve the same autonomous equation $z''+m(S_z)Az=0$. They differ immediately and have the same initial data. Yet $Au_0=4u_0$, $Au_1=u_1$.

The two terms in the excluded condition (3.2) vanish: $\langle Au_0,u_1\rangle=0$ and $\|A^{1/2}u_1\|^2=m(4)\|Au_0\|^2=16$. All finite-dimensional data and solutions belong to the required Gevrey classes. For the strictly hyperbolic modulus condition choose $\omega(s)=Cs^{1/3}$, $\varphi(s)=1+s$; then $s\omega(1/s)\le C\varphi(s)$. If an unbounded operator is desired, embed the block in a nonnegative diagonal operator on $\ell^2$, with all remaining initial coordinates zero.

# Every exponent below one

Take $A=\operatorname{diag}(1,1,4,4)$ and initial vectors $(1,0,1,0)$, $(0,1,0,2)$. The harmonic solution $v=(\cos t,\sin t,\cos 2t,\sin 2t)$ has $S_v=5$. Neither initial vector is an eigenvector. The departure formula yields $$S_u=5-\frac{34t^{k+2}}{(k+1)(k+2)}+O(t^{k+3}),\qquad
 -S_u'\ge c t^{k+1}$$ on a sufficiently short interval. Define $m$ as before with middle value $1+(S_u^{-1}(s))^k$ and endpoints $1,1+T^k$. Then both harmonic and departing solutions solve the same equation. For $\alpha=k/(k+2)$, $$t^k-\tau^k\le(t^{k+2}-\tau^{k+2})^\alpha
 \le [(k+2)(S_u(\tau)-S_u(t))/c]^\alpha .$$ This follows from subadditivity of the power $\alpha$. Consequently $m$ is globally $\alpha$-Hölder and bounded; taking $k$ large gives any desired exponent below one. The two algebraic terms in (3.2) again vanish, now with both squared norms equal to 17.

# Related work and scope {#related-work-and-scope .unnumbered}

Ghisi and Gobbino [@gg] summarize earlier examples of Arosio and Spagnolo [@as] in one dimension or a common eigenspace; we use that description without asserting an independent check of the full 1984 text. The present examples refute the proposed necessity of a common eigenvalue; they do not contradict the sufficient uniqueness theorem. Open Problem 5 concerns a different singular system with positive elastic increment, and is not claimed.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the inverse-departure construction, verified both examples and the Hölder estimates, and drafted the proof. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the source scope, Taylor expansions, inverse reconstruction and all hypotheses.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
