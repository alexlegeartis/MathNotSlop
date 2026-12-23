# The question

Write $P_r(x)=(n^{-1}\sum_i x_i^r)^{1/r}$ for the power mean, with the geometric mean at $r=0$. A mean is Hardy with constant $H$ when $H$ is the least number such that $\sum_n M(x_1,\ldots,x_n)\le H\sum_n x_n$ for every positive summable sequence. A deviation $E(x,y)$ vanishes at $x=y$ and is continuous and strictly decreasing in $y$ for each $x$. Its mean is the unique root $y$ of $\sum_i E(x_i,y)=0$. Páles and Persson (Páles and Persson 2004, Open Problem 1, p. 525) ask whether, for a deviation mean to be Hardy,

> it is necessary (and also sufficient) that there exist a power $p<1$ and a real constant $C$ such that (10) be valid

where (10) is the uniform comparison $M(x_1,\ldots,x_n)\le C P_p(x_1,\ldots,x_n)$. Sufficiency follows from the power-mean Hardy inequality; we show that necessity fails.



**Theorem 1**. *For every $H>1$ there is a homogeneous concave Hardy deviation mean of constant $H$ for which, for every $p<1$, the ratio $M/P_p$ is unbounded on finite positive vectors.*



# Two tests for a generator

Let $f:(0,\infty)\to\mathbb R$ be continuous and strictly increasing with $f(1)=0$. Then $E(x,y)=f(x/y)$ is a deviation and its mean $M_f$ is homogeneous.



**Lemma 1**. *For $0<r<1$, there exists a constant $C$ with $M_f\le C P_r$ in all lengths if and only if $f(t)=O(t^r)$ as $t\to\infty$.*





*Proof.* Given the growth condition, choose $0<b<-f(1/2)$. There is $K$ with $f(t)\le K t^r-b$ for every $t>0$: use monotonicity below $1/2$, compactness on bounded intervals above $1/2$, and the growth condition at infinity. At $y=M_f(x)$ this gives $0\le K y^{-r}\sum_i x_i^r-nb$.

Conversely, suppose $M_f\le C P_r$, and fix $0<\delta<\min(1,C^{-1})$. For $t>1$ take $n=1+\lfloor f(t)/|f(\delta)|\rfloor$. On the vector $(t,\delta,\ldots,\delta)$ of length $n$, the deviation sum at $1$ is nonnegative, so the mean is at least $1$. Thus $$t^r\ge n(C^{-r}-\delta^r)+\delta^r .$$ Since $n\ge f(t)/|f(\delta)|$ and the coefficient of $n$ is positive, $f(t)=O(t^r)$. ◻



By monotonicity of the power means, existence of a dominating exponent $p<1$ is equivalent to existence of one in $(0,1)$.

For an increasing *concave* $f$ with $f(1)=0$, Páles and Pasteczka (Páles and Pasteczka 2018, Theorem 3.4) prove that $M_f$ is Hardy exactly when $\int_1^\infty f(u)u^{-2}\,du<\infty$. Its Hardy constant is then the unique positive solution $c$ of $\int_0^c f(1/t)\,dt=0$. The mean is itself concave: the perspective $(x,y)\mapsto y f(x/y)$ is concave, and the inequality $\sum_i y f(x_i/y)\ge0$ describes the hypograph $0<y\le M_f(x)$.

# A critical tail with prescribed constant

Fix $H>1$, put $a=H-1-\log H>0$, and define $$f(t)=
 \begin{cases}
 t-1,&0<t\le1,\\[2pt]
 \displaystyle\int_1^t(1+\log u)^{-1-1/a}\,du,&t\ge1 .
 \end{cases}$$ The two one-sided derivatives agree at $1$, and the derivative is positive and nonincreasing on the entire domain. Thus $f$ satisfies the hypotheses just stated. Tonelli and the substitution $z=1+\log u$ give $$\int_0^1 f(1/t)\,dt
   =\int_1^\infty\frac{f(v)}{v^2}\,dv
   =\int_1^\infty\frac{du}{u(1+\log u)^{1+1/a}}=a .$$ For $c>1$ the remaining part of the integral is $\int_1^c f(1/t)\,dt=\log c-c+1$. Its unique cancellation with $a$ occurs at $c=H$. This is an application of the published Hardy-constant criterion, not a new proof of that criterion. For $t\ge2$, $$f(t)\ge\int_{t/2}^t(1+\log u)^{-1-1/a}\,du
 \ge \frac{t}{2(1+\log t)^{1+1/a}} .$$ Consequently $f(t)/t^r\to\infty$ for every $r<1$, and the lemma rules out every proposed power-mean bound.

# Related work and scope

The characterization by subcritical power domination is valid for quasi-arithmetic means (Mulholland’s theorem, as stated in (Páles and Persson 2004, Theorem B)); the counterexamples are deviation means. The simpler finite/infinite criterion for their Hardy constants is due to (Páles and Pasteczka 2018). The extra freedom in the generator allows the Hardy integral to converge at the critical power exponent $1$. This concerns Open Problem 1 of (Páles and Persson 2004), not their separate questions about Gini means.

# AI Usage

OpenAI Dot designed the logarithmic-tail generator, obtained its prescribed constant by the cited integral theorem, and derived the power-growth test.

# AI Reviewers

A second OpenAI Dot agent checked the original problem and the 2018 Hardy theorem, the power-growth equivalence, concavity of the constructed mean, and the prescribed Hardy constant. No human review or formal proof-assistant verification is claimed.





Páles, Zsolt, and Paweł Pasteczka. 2018. “On the Best Hardy Constant for Quasi-Arithmetic Means and Homogeneous Deviation Means.” *Mathematical Inequalities & Applications* 21: 585–99. <https://doi.org/10.7153/mia-2018-21-43>.





Páles, Zsolt, and Lars-Erik Persson. 2004. “Hardy-Type Inequalities for Means.” *Bulletin of the Australian Mathematical Society* 70: 521–28. <https://doi.org/10.1017/S0004972700034778>.




