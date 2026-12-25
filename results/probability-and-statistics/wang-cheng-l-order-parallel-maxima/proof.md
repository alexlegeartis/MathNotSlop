# The conjecture

Let $T(\lambda)$ be the maximum of independent exponential random variables with positive sorted rates $\lambda=(\lambda_1,\ldots,\lambda_n)$. Wang and Cheng [Wang and Cheng, 2021/2022, Eq. (2), p. 3 of the author manuscript](https://www.columbia.edu/~bc2159/LR5.pdf#page=3) conjectured that $\lambda\succ^l\mu$ implies $T(\lambda)\ge_{lr}T(\mu)$. They prove $n\le5$ and report numerical evidence through $n=10$. Their l-order means $\mu-\lambda$ lies in the cone of basic l-vectors, including the all-ones vector. Thus it suffices to give a counterexample with $\mu=\lambda+\mathbf1$.

**Theorem 1**. There is a counterexample to the general l-order implication with $n=2^{27}+1$ and 

$$
\lambda=(1,32,\ldots,32),\qquad \mu=(2,33,\ldots,33).
$$

 For each $n\ge2^{27}+1$, a two-rate counterexample exists with the same additive unit increase. Moreover the local reversed derivative gap can grow as $(\log_2 n)/14$.

# A density score calculation

Let $F_\lambda(t)=\prod_i(1-e^{-\lambda_i t})$ for $t>0$ and $f_\lambda=F_\lambda'$. Put 

$$
A_\lambda=\sum_i\frac{\lambda_i}{e^{\lambda_i t}-1},\quad
 B_\lambda=\sum_i\frac{\lambda_i^2e^{\lambda_i t}}{(e^{\lambda_i t}-1)^2}.
$$

 Then $f_\lambda=F_\lambda A_\lambda$, $A_\lambda'=-B_\lambda$, and 

$$
S_\lambda(t):=(\log f_\lambda)'(t)=A_\lambda-B_\lambda/A_\lambda.
$$

 The likelihood-ratio order in the conjecture requires $f_\lambda/f_\mu$ to be nondecreasing. Thus $S_\lambda<S_\mu$ at one time suffices to refute it.

Use the explicit rates in the theorem, with $m=2^{27}$ copies of the large rate, and $t=\log 2$. Put $\varepsilon=(2^{32}-1)^{-1}$. Direct substitution gives 

$$
A_\lambda=2+\varepsilon,\qquad B_\lambda=2+32(1+\varepsilon)^2,
$$

 so $A_\lambda^2+15A_\lambda-B_\lambda=-45\varepsilon-31\varepsilon^2<0$. Hence $S_\lambda<-15$. For the shifted rates, 

$$
A_\mu=\tfrac23+\tfrac{33}{64}(1-2^{-33})^{-1}>227/192,
$$

 

$$
B_\mu=\tfrac{16}{9}+\tfrac{1089}{64}(1-2^{-33})^{-2}<19.
$$

 The last comparison follows from $(1-2^{-33})^{-2}<1001/1000$. Also $(227/192)^2+15(227/192)>19$. Therefore $S_\mu>-15$. The log density ratio strictly decreases locally. This is a failure of the likelihood-ratio order itself, not just of a sufficient reversed-hazard condition.

# Counterexamples for every large size

For $m\ge 2^{27}$ choose $y\ge32$ such that $m y/(2^y-1)=1$. This has a unique solution because $(2^y-1)/y$ is strictly increasing and unbounded for $y>0$. Take $\lambda=(1,y^m)$, with $y$ repeated $m$ times, and $\mu=\lambda+\mathbf1$. Again $t=\log2$ gives $A_\lambda=2$ and $B_\lambda=2+y2^y/(2^y-1)$, whence $S_\lambda\le1-y/2$. For $\mu$, define 

$$
h=\frac{m(y+1)}{2^{y+1}-1}
 =\left(1+\frac1y\right)\frac{2^y-1}{2^{y+1}-1},
 \qquad q=\frac{2^{y+1}}{2^{y+1}-1}.
$$

 Now $49/100\le h\le33/64$, $q\le1+2^{-32}$, $A_\mu=2/3+h\ge347/300$, and $B_\mu=16/9+(y+1)hq$. The two terms in $B_\mu/A_\mu$ are bounded by $77/50$ and $(y+1)\cdot 7/16$ respectively: the latter uses $(99/227)(1+2^{-32})<7/16$. It follows that 

$$
S_\mu-S_\lambda\ge y/16-437/240>0.
$$

 As $m\to\infty$, $y\sim\log_2m$, $h=1/2+O(y^{-1})$ and $q\to1$ exponentially. Thus $S_\lambda=-y/2+O(1)$ and $S_\mu=-(3/7)y+O(1)$, giving the asserted asymptotic gap.

# A smaller exact witness

Another counterexample has $n=1{,}500{,}001$, with $\lambda=(1,1791^{n-1})$, $\mu=(41,1831^{n-1})$, and $t=\log(101/100)$. Here $\mu-\lambda=40\mathbf1$. For rates $(x,y^m)$ at this time put $u=101^x,v=100^x,U=101^y,V=100^y$, $a=u-v,b=U-V$. Then the density-score sign relative to a constant $c$ is the sign of the integer 

$$
(xvb+myVa)^2-c(xvb+myVa)ab
 -x^2uvb^2-my^2UVa^2.
$$

 For $c=-507$ the two signs are negative and positive respectively, as verified by the accompanying exact integer check. Adding sufficiently large rates to both vectors, increased by the same 40, preserves the strict violation by continuity because their contributions to $A,B$ vanish as the added rates tend to infinity. Thus no claim that the first failing dimension is as large as the explicit elementary construction is necessary.

The small-$n$ theorem of Wang and Cheng and the earlier two-component results remain unaffected. The ordinary stochastic comparison for these equal-increment examples holds by coupling the exponential variables; the failure is specifically likelihood-ratio ordering. No minimal counterexample size is claimed.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot derived the counterexamples, checked the original conjecture and ran the exact integer sign computation.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI Dot review checked the primary order convention, density score, rational inequalities and the integer certificate. No external or formal verification is claimed.
