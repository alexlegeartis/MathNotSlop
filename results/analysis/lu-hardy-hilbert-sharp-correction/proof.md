# Question and answer

For $p,q>1$, $1/p+1/q=1$, and $n\ge1$, write $$\omega(q,n)=\sum_{k=1}^\infty\frac{(n/k)^{1/q}}{k+n}.$$ Lü (Lü 2004, Lemma 1.4) obtained $$\omega(q,n)<\frac{\pi}{\sin(\pi/p)}-
 \frac{1}{2n^{1/p}+(2/a)n^{-1/q}},$$ and its counterpart with $p,q$ interchanged, for a range of positive parameters $a$. Remark 2.4 asks for the best constant in the correction

> $\displaystyle \frac{1}{2n^{1/p}+(2/a)n^{-1/q}}.$

The original lemma treats $n\ge3$ and $n=1,2$ separately.



**Theorem 1**. *Let $H_n=\sum_{k=1}^n1/k$, let $\gamma$ be Euler’s constant, and put $d_n=n(H_n-\log n-\gamma)$. For fixed $n$, the largest $a$ valid for all conjugate exponents is $$a_n=\frac{2d_n}{n(1-2d_n)}.$$ The sharp uniform constant for $n\ge3$ is $a_3\approx5.73083168$. For $n=1,2$, and also for all $n\ge1$, it is $$a_1=\frac{2(1-\gamma)}{2\gamma-1}\approx5.47537000 .$$ Both original inequalities remain strict at their optimal parameter for every finite pair of conjugate exponents.*



# A monotone integral–sum deficit

Put $r=1/q\in(0,1)$, $h_r(x)=x^{-r}/(1+x/n)$, and let $$D_n(r)=\int_0^\infty h_r(x)\,dx-\sum_{k=1}^\infty h_r(k).$$ The beta integral gives $D_n(r)=n^{1-r}(\pi/\sin(\pi r)-\omega(q,n))$. Thus the desired bound is $D_n(r)>1/(2+2/(an))$.

We claim $D_n'(r)>0$. Differentiation is justified for $0<r<1$ by local uniform domination of both integral and series. Write $h=h_r$ and $g(x)=h(x)\log x$ for $x\ge1$. Then $$D_n'(r)=\int_0^1(-\log x)h(x)\,dx
 -\left[\int_1^\infty g(x)\,dx-\sum_{k=1}^\infty g(k)\right].$$ Since $h$ decreases, the first integral is at least $h(1)$. Also $g(1)=g(\infty)=0$, so the bracket is a trapezoidal error. The usual integral error formula on each unit interval bounds its absolute value by $\frac18\int_1^\infty|g''|$.

Since $h$ is positive, decreasing and convex, put $$I=\int_1^\infty h(x)x^{-2}\,dx,\qquad
 J=\int_1^\infty -h'(x)x^{-1}\,dx.$$ Integration by parts gives $I+J=h(1)$ and $\int_1^\infty(\log x)h''(x)\,dx=J$. Using $g''=-h/x^2+2h'/x+(\log x)h''$, we get $$\int_1^\infty|g''|\le I+3J\le3h(1),
 \qquad D_n'(r)\ge\tfrac58 h(1)>0.$$

For the endpoint $r\downarrow0$, write the deficit as the sum of nonnegative cell errors $$D_n(r)=\sum_{k\ge1}\int_{k-1}^k(h_r(x)-h_r(k))\,dx.$$ For integer $R\ge1$ the tail is at most $h_r(R)\le n/R$, uniformly for $r\ge0$. The finitely many remaining cell errors converge by domination. Since the cell errors for $r=0$ summed to $R$ equal $$n\bigl[\log((n+R)/n)-(H_{n+R}-H_n)\bigr],$$ we obtain $D_n(0+)=d_n$. This handles the endpoint where the separate integral and series diverge. In particular $D_n(r)>d_n$ for every $r>0$.

# Optimizing the integer index

The standard harmonic remainder bounds $$\tfrac12-\frac1{12n}<d_n<\tfrac12-\frac1{12n}+\frac1{120n^3}$$ follow, for example, by writing the cell errors of $h_0(x)=n\int_0^\infty e^{-nt-tx}\,dt$ and using Tonelli: $$d_n=n\int_0^\infty e^{-nt}\left(\frac1t-\frac1{e^t-1}\right)\,dt .$$ The classical partial fraction expansion of $\coth(t/2)$ expresses the bracket as $$\tfrac12-\frac t2\sum_{k\ge1}\frac1{\pi^2k^2+t^2/4}.$$ Using $1/A-B/A^2<1/(A+B)<1/A$ gives the displayed harmonic bounds after integration. In particular $0<d_n<1/2$, and solving $1/(2+2/(an))=d_n$ proves the fixed-index formula and strictness. Any larger $a$ fails for sufficiently small $r$.

The lower harmonic bound gives $a_n>6-1/n$. At $n=3$, the upper bound gives $d_3<1531/3240$ and $a_3<1531/267<23/4$. For every $n\ge4$, $a_n>6-1/n\ge23/4$. This proves the first uniform optimum.

At $n=1$, $a_1<11/2$ is equivalent to $\gamma>15/26$. The upper bound for $d_2$ yields $\gamma>1.2703125-\log2$, so $\gamma>15/26$ follows from $\log2<0.6932$, directly from the geometric series for $2\operatorname{arctanh}(1/3)$. For every $n\ge2$, $a_n>6-1/n\ge11/2$. This proves the second uniform optimum and completes the answer. Interchanging $p,q$ leaves the optimization unchanged. $\square$

# Related Work

The original paper builds on strengthened Hardy–Hilbert inequalities of Yang and Debnath (Yang and Debnath 1998), and earlier refinements summarized in (Lü 2004). The distinct earlier problem concerning a correction of the form $\theta/\sqrt n$ was answered by Gao, as recorded in (Debnath and Yang 2012). Here we optimize the specific parameter in Lü’s Question, not all possible weights in the bilinear Hardy–Hilbert inequality. The contribution is the exponent monotonicity of the integral–sum deficit, yielding the exact parameters from classical harmonic quantities. No absolute novelty claim is made beyond the literature and public problem collections checked.

# AI Usage

OpenAI Dot’s independent mathematics research agent developed the derivative and trapezoidal error argument, limiting deficit and exact uniform constants.

# AI Reviewers

A separate OpenAI Dot agent independently reviewed the original weight coefficient scope, scaling, differentiation, trapezoid estimate, endpoint limit and rational comparisons. No formal verification is claimed.





Debnath, Lokenath, and Bicheng Yang. 2012. “Recent Developments of Hilbert-Type Discrete and Integral Inequalities with Applications.” *International Journal of Mathematics and Mathematical Sciences* 2012: 871845. <https://doi.org/10.1155/2012/871845>.





Lü, Zhongxue. 2004. “On Further Strengthened Hardy–Hilbert’s Inequality.” *International Journal of Mathematics and Mathematical Sciences* 2004 (27): 1423–27. <https://doi.org/10.1155/S0161171204205270>.





Yang, Bicheng, and Lokenath Debnath. 1998. “On New Strengthened Hardy–Hilbert’s Inequality.” *International Journal of Mathematics and Mathematical Sciences* 21 (2): 403–8.




