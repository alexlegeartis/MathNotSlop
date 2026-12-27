::: slopquestion
For sufficiently small favorable-weight parameter $\lambda>0$, is there a finite threshold $\mu_*(\lambda)$ above which the indefinite population equation admits no nontrivial positive solutions?
:::

Consider $u''+(\lambda a^+-\mu a^-)g(u)=0$ on $[0,T]$, with $a\in L^1$, nonzero positive and negative parts, $g$ Lipschitz on $[0,1]$ with constant $L$, positive inside and zero at endpoints. The four boundary conditions are the Dirichlet or Neumann condition at either end. Positive solutions are nontrivial as in [@fs]; the constant 1 in the pure Neumann case is excluded.

# Explicit threshold

Set $A=\int a^+$, $B=\int a^-$, $P=\int a^+g(u)$ and $N=\int a^-g(u)$. Both nonlinear integrals are positive: a solution touching 1 at an interior point or a Neumann endpoint would be identically 1 by the Lipschitz IVP uniqueness. At any positive solution, $u'(0)\ge0\ge u'(T)$ by the boundary conditions, so integrating forward and backward gives $$-\lambda P\le u'(t)\le\lambda P,\qquad \mu N\le\lambda P.$$ Let $p=P/A$, $q=N/B$ and $D$ be the Wasserstein-1 distance between the probabilities $a^+dt/A$ and $a^-dt/B$, at most $T$. Comparing $g(u)$ under any coupling and using the Lipschitz bound gives $|p-q|\le L\lambda ApD$. Therefore if $\delta=\lambda LAD<1$, $$\mu\le\frac{\lambda A}{B(1-\delta)}.$$ This proves Conjecture 1 in its full generality, e.g. $\lambda_*=1/(2LAT)$ and $\mu_*=2\lambda A/B$ suffice. For any Dirichlet endpoint, in fact $M=\max u\le T\|u'\|_\infty\le\lambda LAT M$, excluding every $\mu$ if $\lambda LAT<1$.

# All small-parameter Neumann solutions

In the Neumann--Neumann case assume $\epsilon=\lambda LAT\le1/32$. Fix $c\in(0,1)$, write $u=c+g(c)v$, and set $r=1/(2L)$. On $|z|\le r$, put $H_c(z)=g(c+g(c)z)/g(c)$. Because $g(c)\le L\min(c,1-c)$, the argument is interior, $1/2\le H_c\le3/2$, and the Lipschitz constant is at most $L$. For $\|v\|_\infty\le r$ define $$R_c(v)=\frac{\int a^+H_c(v)}{\int a^-H_c(v)},\quad
\mathcal F_c(v)(t)=-\lambda\int_0^t(t-s)[a^+(s)-R_c(v)a^-(s)]H_c(v(s))\,ds.$$ The ratio lies in $[A/(3B),3A/B]$ and $\|\mathcal F_c(v)\|_\infty\le6\lambda AT\le3/(16L)<r$. If $d=\|v-w\|_\infty$, the numerator and denominator differences are at most $ALd,BLd$, respective denominators at least $B/2$ and numerator at most $3A/2$. Consequently $|R_c(v)-R_c(w)|\le8ALd/B$. Splitting the integrand difference into three terms bounds its $L^1$ norm by $16ALd$. Thus $\mathcal F_c$ is a contraction with factor $16\epsilon\le1/2$. The unique fixed point $v_c$ gives a nontrivial positive solution $u_c=c+g(c)v_c$ and $\mu_c=\lambda R_c(v_c)$, since the integral ratio enforces the final Neumann derivative. Conversely for any such solution $c=u(0)$ and $M_g=\max g(u)$, one has $\|u'\|_\infty\le\lambda AM_g$ and $M_g\le g(c)+\epsilon M_g$. Hence $\|(u-c)/g(c)\|_\infty\le\lambda AT/(1-\epsilon)<r$, so the solution must be this fixed point. Continuity of $c\mapsto\mu_c$ follows by joint continuity on the interior and uniform contraction. The attainable values of $\mu$ are exactly its image interval.

# Sharp asymptotic strip

Assume also $g\in C^1[0,1]$. Uniformly in $c$, $v_c=O(\lambda)$, and $H_c(v)=1+g'(c)v+o(\lambda)$ uniformly by the modulus of continuity of $g'$. Let $q_0=a^+-(A/B)a^-$ and $z(t)=-\int_0^t(t-s)q_0(s)ds$. The fixed point yields $v_c=\lambda z+O(\lambda^2)$ uniformly, and expanding the ratio gives $$\mu_c(\lambda)=\frac{\lambda A}{B}
+\frac{\lambda^2g'(c)}B\int_0^T q_0(t)z(t)dt+o(\lambda^2).$$ Integration by parts gives $E=\int q_0z=\int(z')^2>0$, since $z''=-q_0$, the integral of $q_0$ is zero and $q_0$ is not zero. Thus the infimum and supremum of feasible parameters are $$\frac{\lambda A}{B}+\frac{\lambda^2E}{B}\min_{[0,1]}g'+o(\lambda^2),\quad
\frac{\lambda A}{B}+\frac{\lambda^2E}{B}\max_{[0,1]}g'+o(\lambda^2).$$ Uniformity ensures endpoint extrema of $g'$ can be approached from interior $c$. For the source example $a(t)=\sin(\pi t)$, $T=3$, $g(s)=s^2(1-s)$, direct integration gives $A=4/\pi$, $B=2/\pi$, $E=5/\pi^2$. The lower and upper strip edges are $2\lambda-5\lambda^2/(2\pi)+o(\lambda^2)$ and $2\lambda+5\lambda^2/(6\pi)+o(\lambda^2)$. Positive Neumann solutions can lie below the zero-mean line, which is not a necessary consequence of the source's sufficient large-parameter multiplicity theorem.

# Scope and prior

Feltrin, Sovrano and Tellini [@fst] already settled the conjecture in the cubic, symmetric step-weight Neumann setting; that restricted case is credited. Boscaggin and Garrione [@bg] treated related small-parameter exclusion under different assumptions on $g$ and the weight. The above argument covers the full original hypotheses and the small-parameter Neumann solution strip; the other original multiplicity conjecture is not claimed.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the boundary derivative/Wasserstein estimate, uniform normalized contraction and sharp expansion. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked all boundary signs, ratio estimates, contraction constants, exhaustive parametrization and uniform asymptotic derivation.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
