# The question

For an open convex set $D\subseteq\mathbb R^n$, call $p:D\to\mathbb R^n$ *$\varepsilon$-nondecreasing* when $$\langle p(v)-p(w),v-w\rangle\ge -\varepsilon\|v-w\|\qquad(v,w\in D).$$ Here the norm is Euclidean, and *monotone* means $0$-nondecreasing. In 2019 Páles asked whether every such $p$ has a monotone approximation $q:D\to\mathbb R^n$ with $\|p-q\|_\infty\le c_n\varepsilon$, where $c_n$ depends only on dimension (Páles 2019, 321, Open Problem).

In dimension one the optimal constant is $1/2$ (Páles 2003, 2019): indeed, $q(x)=\sup_{v\le x,\,v\in D}p(v)-\varepsilon/2$ is monotone and has the claimed error. A downward jump of height $\varepsilon$ shows sharpness. Goswami and Páles (Goswami and Páles 2020) study more general error functions for scalar functions on intervals. In the vector problem the order is defined by the inner product rather than componentwise.



**Theorem 1**. *In every dimension $n\ge2$ the answer is no. On the fixed strip $D=\mathbb R\times(-1,1)$, for each $A>0$ the analytic field $$p_A(x,y)=\bigl(0,A\sin(x/(2A))\bigr)$$ is $1$-nondecreasing and its exact uniform distance to the monotone fields on $D$ is $A$.*





*Proof.* For any $1/2$-Lipschitz function $g:\mathbb R\to\mathbb R$, the field $(x,y)\mapsto(0,g(x))$ on the strip is $1$-nondecreasing: for $(x,y),(s,z)\in D$, $$|(g(x)-g(s))(y-z)|\le |x-s|\le\|(x,y)-(s,z)\|.$$ This applies to $g(x)=A\sin(x/(2A))$. The zero field attains error $A$.

Suppose a monotone $q=(q_1,q_2)$ attains error $C<A$. Along each horizontal line $q_1(x,y)$ is nondecreasing in $x$ and bounded by $C$ in absolute value. Let $a(y)=\lim_{x\to+\infty}q_1(x,y)$. Also $|q_2|\le A+C$. Fix $y,z\in(-1,1)$ and $t,u\in\mathbb R$. With $T=4\pi A$, apply monotonicity at $(t+kT,y),(u+kT,z)$: $$(t-u)\big(q_1(t+kT,y)-q_1(u+kT,z)\big)\ge-2(A+C)|y-z|.$$ Letting $k\to\infty$ and varying $t-u$ arbitrarily gives $a(y)=a(z)$.

Now choose $y>z$, and choose $t,u$ with $g(t)=-A$ and $g(u)=A$. For every $k$, the vertical term in the monotonicity inequality is at most $-2(A-C)(y-z)$. The horizontal term tends to zero, a contradiction.

In higher dimension use $D\times\mathbb R^{n-2}$ and append zero coordinates. Restriction to one two-dimensional slice and projection onto its first two coordinates preserve monotonicity and do not increase the approximation error. ◻



Even if one requires $D$ to be bounded, there is no constant uniform over such domains. Fix $A>C$ and exhaust the strip by bounded open rectangles. If a $C$-close monotone approximant existed on each rectangle, consider the compact product $\prod_{v\in D}\overline B(p_A(v),C)$. The monotonicity inequalities, one closed constraint per pair in $D$, would have the finite-intersection property, since any finite set of points lies in one rectangle. Their intersection would give the excluded approximant on $D$.

# One field at infinite distance

The preceding fields are bounded, so their distances are finite. A single analytic field on the same strip can fail every finite uniform error bound.



**Theorem 2**. *Let $\phi(x)=\log(1+x^2)$ and $g(x)=\tfrac12\int_0^x\sin\phi(s)\,ds$. Then $p(x,y)=(0,g(x))$ is real analytic and $1$-nondecreasing on $D$, but $\|p-q\|_\infty=\infty$ for every monotone $q:D\to\mathbb R^2$.*





*Proof.* Since $|g'|\le1/2$, the strip estimate applies. Suppose a monotone $q$ is within $C<\infty$ of $p$. As above $a(y)=\lim_{x\to+\infty}q_1(x,y)$ exists for each $y$. Fix $y>z$ and $H>4C$.

Consider $s_k\to+\infty$ with $\phi(s_k)=3\pi/2+2\pi k$. Because $\phi'(x)\to0$ as $x\to+\infty$, $g'(s_k+u)\to-1/2$ uniformly for $|u|\le H$. Hence $g(s_k+H)-g(s_k)\to-H/2$. At $(s_k+H,y),(s_k,z)$, the difference of the second components of $q$ is at most $g(s_k+H)-g(s_k)+2C$. Monotonicity and the horizontal limits give $$H(a(y)-a(z))\ \ge\ (y-z)(H/2-2C)>0 .$$ Instead choose $r_k\to+\infty$ with $\phi(r_k)=\pi/2+2\pi k$. Now $g'(r_k+u)\to1/2$ uniformly for $|u|\le H$, so $g(r_k-H)-g(r_k)\to-H/2$. Using $(r_k-H,y),(r_k,z)$ gives $$-H(a(y)-a(z))\ \ge\ (y-z)(H/2-2C)>0 ,$$ which is incompatible with the first bound. ◻



#### AI Usage.

OpenAI Dot derived the periodic counterexample and exact distance, developed the analytic example at infinite distance, and prepared the exposition and source comparison.

#### AI Reviewers.

A second OpenAI Dot research agent independently checked the periodic argument and the higher-dimensional reduction. The two agents separately checked the opposing slope limits in the analytic example. The proofs were not formalized in a proof assistant.





Goswami, Angshuman R., and Zsolt Páles. 2020. “On Approximately Monotone and Approximately Hölder Functions.” *Periodica Mathematica Hungarica* 81: 65–87. <https://doi.org/10.1007/s10998-020-00351-0>.





Páles, Zsolt. 2003. “On Approximately Convex Functions.” *Proceedings of the American Mathematical Society* 131 (1): 243–52. <https://doi.org/10.1090/S0002-9939-02-06552-8>.





———. 2019. “Remark (Open Problem on the Stability of Monotonicity).” *Annales Mathematicae Silesianae* 33: 319–21. <https://doi.org/10.2478/amsil-2019-0002>.




