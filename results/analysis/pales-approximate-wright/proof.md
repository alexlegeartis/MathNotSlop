#### The question.

Let $I$ be an open real interval and let $\varepsilon,\delta\ge0$. Páles asked in Problem 4 of the 2001 ICFEI report (Páles 2001, 83) whether every $f:I\to\mathbb R$ satisfying $$\tag{1}
 f(tx+(1-t)y)+f((1-t)x+ty)
 \le f(x)+f(y)+4\delta+4\varepsilon t(1-t)|x-y|$$ for $x,y\in I$ and $0\le t\le1$ is a sum $A+g+h+\ell$, where $A$ is additive, $g$ convex, $h$ bounded and $\ell$ Lipschitz. No regularity of $f$ is assumed.

> Does the stated approximate Wright inequality imply a decomposition into an additive, a convex, a bounded and a Lipschitz function? *Páles, Problem 4, p. 83 (2001); paraphrase.*



**Theorem 1**. *The answer is yes. More precisely, one can take $A:\mathbb R\to\mathbb R$ additive so that $F=f-A$ satisfies $$F(tx+(1-t)y)\le tF(x)+(1-t)F(y)
       +4\delta+8\varepsilon t(1-t)|x-y|.$$*





*Proof.* Exhaust $I$ by nested bounded nonempty open intervals $J_k$. On $J_k$ the defect in (1) is bounded by $4\delta+\varepsilon\,\operatorname{diam}J_k$. Mrowiec’s stability theorem (Mrowiec 2003) applies to a real function on an open convex subset of $\mathbb R^N$ when the defect is bounded by a fixed nonnegative constant: it gives a Wright-convex function at bounded uniform distance. Apply it here with $N=1$ and with its parameter (half the constant defect) set to $2\delta+\varepsilon\,\operatorname{diam}J_k/2$. Ng’s theorem (Ng 1987) writes the exact Wright-convex approximant as a convex function plus the restriction of an additive function. Thus $f=A_k+g_k+b_k$ on $J_k$, with $b_k$ bounded. For each $k$, subtracting the formulas on any nondegenerate compact subinterval of $J_1$ shows that the additive function $A_k-A_1$ is bounded there, so is linear on $\mathbb R$. Hence $F=f-A_1$ is bounded on every compact subinterval of $I$. It still satisfies (1), because the two inner arguments sum to $x+y$.

Fix $a<b$ in $I$, put $d=b-a$, and set $$H(u)=F(a+ud)-(1-u)F(a)-uF(b)\qquad(0\le u\le1).$$ It is bounded, with $H(0)=H(1)=0$, and satisfies the rescaled Wright bound with $\varepsilon d$ in place of $\varepsilon$. For $u,v\in[0,1)$ with $0<u+v\le1$, use $0,u+v$ as the outer points and $u,v$ as the inner ones. The variable penalty divided by $4\varepsilon d$ (where the quotient denotes the coefficient even if $\varepsilon=0$) is $uv/(u+v)\le\min(u,v)\le\min(u,1-u)$. For $u+v>1$ use the outer points $u+v-1,1$; the corresponding coefficient is $(1-u)(1-v)/(2-u-v)\le\min(1-u,1-v)\le\min(u,1-u)$. The case $u=v=0$ is immediate. Consequently $$H(u)+H(v)\le H(\{u+v\})+D_u,\qquad
 D_u=4\delta+4\varepsilon d\min(u,1-u),$$ where $\{\cdot\}$ is fractional part; at $u+v=1$ use $H(1)=H(0)$. Starting at $v=0$ and iterating rotation by $u$ gives $jH(u)\le H(\{ju\})+jD_u$. Divide by $j$ and use boundedness. This proves $H(u)\le D_u$, also for $u=1$ by the endpoint value. Since $\min(u,1-u)\le2u(1-u)$, the asserted approximate convexity follows.

Páles’s characterization of $(\varepsilon',\delta')$-convex functions on an open interval (Páles 2003) now gives $F=g+h+\ell$ with the required properties. If that characterization is stated with strictly positive parameters, one can simply increase the parameters first, since no constants for the summands are required. ◻



# Related Work

The original question credits Mrowiec for the constant-defect case; Mrowiec’s published theorem followed in 2003. The new step here is the rotation argument turning a distance-dependent Wright defect into an ordinary approximate convexity bound on a single additive residual. Olbryś (Olbryś 2023) addresses a different Páles question, involving two functions and a cross-increment inequality. No historical priority claim is made.

The later companion, [Note 862](https://mathnotslop.github.io/notes/pales-mixed-wright-stability/), proves the same decomposition with refined separate bounds on the two error terms.

# AI Usage

OpenAI Dot developed the exhaustion and circle-rotation argument and prepared the proof.

# AI Reviewers

A separate OpenAI Dot review checked both rotation branches, the consistency of the additive terms on the exhaustion, the hypotheses of the two decomposition steps, and the exact scope of the original report.





Mrowiec, Jacek. 2003. “On the Stability of Wright-Convex Functions.” *Aequationes Mathematicae* 65: 158–64. <https://doi.org/10.1007/s000100300010>.





Ng, C. T. 1987. “Functions Generating Schur-Convex Sums.” In *General Inequalities 5*, edited by Wolfgang Walter, 80:433–38. International Series of Numerical Mathematics. Birkhäuser.





Olbryś, Andrzej. 2023. “Remarks on Wright-Convex Functions.” *Aequationes Mathematicae*. <https://doi.org/10.1007/s00010-023-01024-2>.





Páles, Zsolt. 2001. “On $(\varepsilon,\delta)$-Wright-Convex Functions.” Problem 4, report of the 8th International Conference on Functional Equations and Inequalities, Złockie, September 10–15, p. 83. <https://icfei.uken.krakow.pl/08ICFEI/report.pdf#page=21>.





———. 2003. “On Approximately Convex Functions.” *Proceedings of the American Mathematical Society* 131 (1): 243–52.




