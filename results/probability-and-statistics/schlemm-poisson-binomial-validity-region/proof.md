# The region

Let $X=B_1+B_2-p_1-p_2$, where the $B_i$ are independent Bernoulli variables with means $p_i$. Write $d=(1-p_1)(1-p_2)$, $f=p_1p_2$ and $e=1-d-f$. Schlemm’s Problem 2 (Schlemm 2014, Problem 2, p. 3 of preprint) asks:

> *Characterise the set of parameters $\langle p_1,p_2\rangle$ such that inequality (1.6) holds.*

The inequality in question is $\log\mathbb Ee^{tX}\le c t^2$ for all $t\in\mathbb R$, with $c=(f-d)/\log(f/d)$ interpreted by continuity.



**Theorem 1**. *For $0<p_1,p_2<1$ and $f\ne d$, the inequality holds exactly when $$-\log(e+2\sqrt{df})\ \ge\ \tfrac14(f-d)\log(f/d).$$ Equivalently it suffices to test $t=\tfrac12\log(d/f)$. On the line $p_1+p_2=1$ the criterion is $p_1p_2\ge1/6$. On the boundary of the closed parameter square the four corners, and only the four corners, qualify. Whenever the bound holds, $c$ is best possible.*





*Proof.* Put $a=\tfrac12\log(f/d)$, $b=e/(2\sqrt{df})$ and $F(s)=\log(b+\cosh s)$. The inequality $b\ge1$ follows by applying AM–GM to $p_1(1-p_2)$ and $p_2(1-p_1)$. Directly, $$\log\mathbb Ee^{tX}=F(a+t)-F(a)-F'(a)t,\qquad F'(a)=f-d.$$ For $a\ne0$, $c=F'(a)/(2a)$; at $a=0$ it is $F''(0)/2$. Therefore, with $\Phi(x)=F(\sqrt{x})$ and $z=a^2$, the desired parabola majorizes the logarithmic transform exactly when the tangent to $\Phi$ at $z$ (the right tangent if $z=0$) majorizes $\Phi$ on $[0,\infty)$.

For $s>0$ the sign of $\Phi''(s^2)$ is the sign of $$N(s)=s(1+b\cosh s)-\sinh s(b+\cosh s),\qquad
 N'(s)=\sinh s\,(bs-2\sinh s).$$ If $b\le2$, then $N(s)<0$ and all tangents qualify. Otherwise $\sinh s/s$ strictly increases from $1$ to infinity. Thus $N$ increases from zero and then decreases to $-\infty$. For some $v>0$, $\Phi$ is strictly convex up to $v$ and strictly concave afterwards. A tangent at $0<z\le v$ misses $\Phi(0)$. A tangent at $z>v$ majorizes $\Phi$ on $[v,\infty)$; on $[0,v]$ its difference with $\Phi$ is concave, so checking zero suffices. Hence for $z>0$ the sole test, also valid when $b\le2$, is $$\Phi(z)-z\Phi'(z)\ge\Phi(0).$$ Here $F(a)-F(0)=-\log(e+2\sqrt{df})$ and $z\Phi'(z)=a(f-d)/2$. This gives the claimed formula. The tested value $x=0$ corresponds to $t=-a$.

At $a=0$ the right tangent qualifies precisely when $b\le2$. Now $d=f$, $b=(1-2f)/(2f)$, so this says $f\ge1/6$. The equality at $t=-2a\ne0$ proves sharpness off that line; at $a=0$ sharpness follows by letting $t\to0$. On an open edge the extended logarithmic mean $c$ is zero and $X$ is nonconstant, so strict Jensen excludes it. At all corners $c=0$ and $X=0$: when both $d,f$ tend to zero their logarithmic mean is squeezed between them. ◻



# Why unimodality misses an open set

Fix $b>2$. The intercept gap $J(z)=\Phi(z)-z\Phi'(z)-\Phi(0)$ starts at zero, has derivative $-z\Phi''(z)$, and tends to infinity as $\sqrt z/2+O(1)$. Its unique positive zero $z_0$ lies beyond $v$. At $z_0$ the tangent gap vanishes at $x=0,z_0$ only. At zero its right derivative is strictly positive by concavity on $[0,v]$ and a positive gap at $v$; at $z_0$ the second derivative of the gap is strictly positive. Taking $a=\sqrt{z_0}$ and returning to $x=(t+a)^2$, both $t=-a$ and $t=-2a$ are nondegenerate equal maxima of $t^{-2}\log\mathbb Ee^{tX}$. These two local maxima persist in a neighborhood. Slightly increasing $z$ makes $J(z)>0$, leaving an open set where the bound holds but unimodality fails. Such $(a,b)$ are realized by the two individual logits $a\pm\operatorname{arcosh}b$; this parametrization is locally invertible for $b>1$. This does not decide the convexity of the unimodality set (Schlemm’s Problem 1).

# Related work

Schlemm (Schlemm 2014) proved the analogous one-Bernoulli result and the two-Bernoulli bound under his strict-unimodality hypothesis. The auxiliary function is already present in Ellis, Otto and Touchette’s mean-field Blume–Emery–Griffiths analysis (Ellis, Otto, and Touchette 2005, sec. 3): their parameter is $b=e^\beta/2$ and their transition at $\beta=\log4$ is exactly $b=2$. This is a proof via reduction; the earlier phase diagram is not a new result here. Our use of it identifies the relevant tangent and converts global validity into a single half-tilt test in the Bernoulli parameters.

# AI Usage

OpenAI Dot developed the Bernoulli-to-tangent reduction, derived the half-tilt test and strict enlargement, checked the earlier phase-diagram interpretation, and drafted the note.

# AI Reviewers

A separate OpenAI Dot review checked the exact question, the tangent-support equivalence and curvature signs, the balanced and boundary cases, and persistence of both local maxima. No human or proof-assistant verification is claimed.





Ellis, Richard S., Peter T. Otto, and Hugo Touchette. 2005. “Analysis of Phase Transitions in the Mean-Field Blume–Emery–Griffiths Model.” *Annals of Applied Probability* 15 (3): 2203–54. <https://doi.org/10.1214/105051605000000421>.





Schlemm, Eckhard. 2014. “The Kearns–Saul Inequality for Bernoulli and Poisson-Binomial Distributions.” <https://doi.org/10.1007/s10959-014-0564-x>.




