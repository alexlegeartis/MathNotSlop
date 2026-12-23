# The question

Alzer and Salinas (Alzer and Salinas 2020) consider functions $f:\mathbb R\to\mathbb R$ satisfying, for all real $x,y$, $$f(x)f(y)-f(xy)\le f(x)+f(y)-f(x+y). \label{eq:as}$$ Fechner (Fechner 2023, Remarks 1–2, p. 562) asks for optimal bounds when $f(0)\ne0$ and asks what regularity is needed:

> We do not know whether the assumption of finite limits at $\pm4$ can be omitted or replaced by another one.



**Theorem 1**. *If $f$ satisfies <a href="#eq:as" data-reference-type="eqref" data-reference="eq:as">[eq:as]</a> and $f(0)\ne0$, then $-1\le f(x)\le2$ for all $x\in\mathbb R$. Both bounds are attained by one function which is continuous away from zero.*





*Proof.* Set $y=0$ in <a href="#eq:as" data-reference-type="eqref" data-reference="eq:as">[eq:as]</a>: $(f(x)-2)f(0)\le0$. Taking $x=0$ as well shows $0<f(0)\le2$, so $f\le2$. Thus $h=f-1$ satisfies $h\le1$, $h(0)>-1$, and $$h(x)h(y)+h(x+y)\le1+h(xy).\label{eq:h}$$ The first estimate is Fechner’s positive-half-line bound (Fechner 2023, proof of Theorem 2, Claim 2). If $h(s)<-1-\sqrt3$ for some $s>0$, <a href="#eq:h" data-reference-type="eqref" data-reference="eq:h">[eq:h]</a> with $x=y=\pm\sqrt s$ gives $h(2\sqrt s),h(-2\sqrt s)<-\sqrt3$. But the product of these last two values is at most $1+h(-4s)-h(0)<3$ by <a href="#eq:h" data-reference-type="eqref" data-reference="eq:h">[eq:h]</a>, a contradiction. Hence $|h|\le C:=1+\sqrt3$ on $(0,\infty)$.

Now fix just one negative factor. For $y>1$, <a href="#eq:h" data-reference-type="eqref" data-reference="eq:h">[eq:h]</a> implies $$h(-y)\ge h(-1)h(y)+h(y-1)-1\ge-C|h(-1)|-C-1 .$$ This bounds $h$ below on both tails. Yet <a href="#eq:h" data-reference-type="eqref" data-reference="eq:h">[eq:h]</a> at equal arguments implies $h(2x)\le2-h(x)^2$. If $h(x)<-2$, then $x\ne0$ and $d_n:=-2-h(2^nx)$ satisfies $d_0>0$ and $d_{n+1}\ge4d_n+d_n^2$. Therefore $h(2^nx)\to-\infty$ while $|2^nx|\to\infty$, contradicting the tail bounds.

For sharpness take $h=-2$ on the negatives, $h=1$ on the positives and $h(0)=0$. Both sides of <a href="#eq:h" data-reference-type="eqref" data-reference="eq:h">[eq:h]</a> equal $2$ for two strictly positive or two strictly negative arguments. For opposite signs the left side is $-2+h(x+y)\le-1$, which is the right side. With one argument zero the inequality is $h(x)\le1$. Thus $f=1+h$ has the asserted properties. ◻



# Related work and scope

Alzer and Salinas (Alzer and Salinas 2020) classified the solutions under convexity or concavity and differentiability at zero. Fechner (Fechner 2023) proved $f\le2$ globally and $f\ge-1$ on $(0,\infty)$ without regularity; assuming finite two-sided limits at $\pm4$, he obtained $f\ge-6$ on $\mathbb R$. Our constants are sharp on the *whole real line*, both without regularity and under those finite-limit assumptions. The example does not settle sharpness within the narrower class of everywhere continuous solutions or determine the best bound restricted to positive arguments.

# AI Usage

OpenAI Dot developed the fixed-factor tail estimate, the dyadic argument and the extremizing example, and drafted the note. No formal verification is claimed.

# AI Reviewers

A separate OpenAI Dot review checked Fechner’s original hypotheses, the positive and negative tail estimates, the dyadic iteration and every sign case in the extremizer. No independent human review is claimed.





Alzer, Horst, and Luis Salinas. 2020. “On the Functional Inequality $f(x)f(y)-f(xy)\le f(x)+f(y)-f(x+y)$.” *Computational Methods and Function Theory* 20: 623–27. <https://doi.org/10.1007/s40315-020-00327-8>.





Fechner, Włodzimierz. 2023. “On a Functional Inequality of Alzer and Salinas.” *Computational Methods and Function Theory* 23: 557–62. <https://doi.org/10.1007/s40315-022-00473-1>.




