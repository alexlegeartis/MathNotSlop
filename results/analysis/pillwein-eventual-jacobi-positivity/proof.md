# The original expression

In the final remarks of Pillwein (Pillwein 2008), the question concerns Eq. (12) of the article, not a claim that all preceding Jacobi kernel inequalities extend to arbitrary parameters. Let $\alpha>-1$, $m=2n+1$, $H=m+\alpha$, and use standard Jacobi polynomials $$U=P_m^{(\alpha,\alpha)}(x),\qquad
 V=P_{m-1}^{(\alpha,\alpha)}(x)-P_{m-1}^{(\alpha,\alpha)}(0).$$ The expression in Eq. (12) can be written $$Q=A U^2-xUV+C V^2,\qquad
 A=\frac{H^2-\alpha^2}{H(2H-1)},\quad C=\frac H{2H+1}.$$



**Theorem 1**. *For $|\alpha|\le1/2$, $Q\ge0$ on $[-1,1]$ for every $m$ (with the removable coefficient interpreted by continuity). For every fixed $\alpha>-1$, there exists $m_0(\alpha)$ such that $Q\ge0$ on $[-1,1]$ for all odd $m\ge m_0(\alpha)$.*





*Proof.* For $|\alpha|\le1/2$, $$4AC=1+\frac{1-4\alpha^2}{4H^2-1}\ge1\ge x^2.$$ Thus the displayed binary quadratic form is positive semidefinite. The single removable case $m=1,\alpha=-1/2$ has $A=1/(1+\alpha)=2$ and $C=1/4$. This is a short human proof of the known-range inequality, not a new positivity claim there.

For fixed $|\alpha|>1/2$ and large $m$, the same argument applies outside the endpoint layer $$1-x^2<\frac{4\alpha^2-1}{4H^2-1}.$$ By parity $Q$ is even. On the positive endpoint write $x=\cos(t/m)$; the layer lies in $0\le t\le T+o(1)$ where $T=\sqrt{\alpha^2-1/4}$.

The classical Mehler–Heine formula (NIST, n.d., 18.11.5), locally uniform in bounded complex $t$, gives $$m^{-\alpha}P_m^{(\alpha,\alpha)}(\cos(t/m))
 \longrightarrow F(t):=(t/2)^{-\alpha}J_\alpha(t)$$ with $F(0)$ interpreted by continuous extension. The same holds for $P_{m-1}$ with the rescaled argument. The value at zero satisfies $$P_{2n}^{(\alpha,\alpha)}(0)
 = \frac{(\alpha+1)_{2n}}{(2\alpha+1)_{2n}}
   \frac{(-1)^n(\alpha+1/2)_n}{n!}
 =\Theta(m^{-1/2})\quad\text{in absolute value},$$ by the Gegenbauer relation and Stirling’s formula, when $\alpha\ne-1/2$. Thus for $\alpha<-1/2$ the zero value dominates the two endpoint polynomials uniformly; dividing $Q$ by its square gives the limit $1/2$.

Suppose now $\alpha>1/2$. Then $P_{m-1}(0)=o(m^{\alpha-1})$. The standard contiguous identity (NIST, n.d.) is $$(1-x^2)P'_m(x)=-mxP_m(x)+(m+\alpha)P_{m-1}(x).$$ Here and below Jacobi superscripts are suppressed. The Mehler–Heine limit and convergence of its derivatives on compact sets imply, uniformly in bounded $t$, $$m^{1-\alpha}(U-V)\longrightarrow D(t)=\alpha F(t)+tF'(t).$$ Indeed writing the left derivative in the contiguous identity by the derivative in $t$ gives $U-P_{m-1}=[(\alpha+m(1-x))U+m\sin(t/m)\partial_tU]/(m+\alpha)$. The zero term is negligible.

Now express $$Q=(A+C-x)U^2+(x-2C)U(U-V)+C(U-V)^2 .$$ The coefficients satisfy $m^2(A+C-x)\to1/4-\alpha^2/2+t^2/2$, $m(x-2C)\to1/2$, $C\to1/2$. Consequently $$m^{2-2\alpha}Q\longrightarrow
 \tfrac12[(D+F/2)^2+(t^2+1/4-\alpha^2)F^2]$$ uniformly on compact intervals. Before the first positive zero of $J_\alpha$, put $R(t)=tJ_\alpha'(t)/J_\alpha(t)+1/2$. The last expression becomes $$\tfrac12 F(t)^2[R(t)^2+t^2+1/4-\alpha^2].$$ The Bessel equation gives $tR'=\alpha^2-t^2-(R-1/2)^2$ and $R(0)=\alpha+1/2$. On $[0,T]$ compare with $B(t)=\sqrt{\alpha^2-t^2}\ge1/2$. At a first crossing from above $R=B$ one would have $tR'=B-1/4>0$ while $B'\le0$, impossible. The same comparison prevents a first positive zero at or before $T$: the logarithmic derivative tends to negative infinity as a simple zero is approached from the left. Thus $F>0$ and $R>B$ throughout $[0,T]$, so the limit is strictly positive uniformly on that compact interval. Continuity extends strict positivity to a slightly larger interval. Uniform convergence now proves positive $Q$ throughout the shrinking layer for sufficiently large $m$. The quadratic form outside the layer was already positive semidefinite. ◻



# Scope and priority

The earlier kernel reductions and Eq. (12) are Pillwein’s, and Mehler–Heine asymptotics, Jacobi contiguous identities, and the Bessel equation are classical. The elementary determinant test replaces the known-range computer-algebra step; the endpoint-layer comparison proves the eventual extension of that specific equation. It is not a proof of positivity of all preceding sums for arbitrary $\alpha$. Targeted searches of the original paper, subsequent literature and Left to Solve did not identify an exact earlier eventual extension.

# AI Usage

An OpenAI research agent located the original final remarks, found the positive-semidefinite reformulation and the endpoint-layer Bessel argument. OpenAI Dot prepared the note.

# AI Reviewers

A separate coordinating OpenAI Dot agent reviewed the discriminant, uniform polynomial limits, coefficient expansions, comparison equation and exact scope. No human or Lean verification claimed.





NIST. n.d. “Digital Library of Mathematical Functions.” <https://dlmf.nist.gov/18.11.E5>.





Pillwein, Veronika. 2008. “Positivity of Certain Sums over Jacobi Kernel Polynomials.” *Advances in Applied Mathematics* 41 (3): 365–77. <https://doi.org/10.1016/j.aam.2007.12.001>.




