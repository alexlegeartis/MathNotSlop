# Original question

Let $L$ be Brownian motion starting from zero, let $X_t=x+\int_0^t L_u\,du$ for $x<0$, and let $T_0$ be the first hit of zero by $X$. After obtaining the Gamma–Beta factorization of $L_{T_0}$ and noting that its logarithm is infinitely divisible, Profeta and Simon ask:

> “The question whether $L_{T_0}$ itself is infinitely divisible is an interesting open problem for Brownian motion.” *[Profeta and Simon, §3.3.2, Remark 7 (2014)](https://math.maths.univ-evry.fr/cprofeta/labo/integratedstable.pdf#page=12); [journal Remark 2 (2015)](https://link.springer.com/content/pdf/10.1007/s00440-014-0577-5.pdf#page=16)*



**Theorem 1**. *For every $x<0$, with initial velocity zero, the distribution of $L_{T_0}$ is not additively infinitely divisible.*



# The density and its convolution kernel

A positive change of scale does not affect infinite divisibility. By the original Brownian-case factorization (Profeta and Simon 2015, sec. 3.3.2), it therefore suffices to study $V=(G/B)^{1/3}$, where $G\sim\Gamma(5/6)$ and $B\sim\operatorname{Beta}(1/6,1/6)$ are independent. Mixing the density conditional on $B=u$ gives a density proportional to $v^{3/2}\int_0^1(1-u)^{-5/6}e^{-uv^3}\,du$. Since $\int_0^1u^n(1-u)^{-5/6}\,du/n!=
 \Gamma(1/6)/\Gamma(n+7/6)$, we can suppress a positive constant and write $$f(v)=v^{\alpha-1}\sum_{n\ge0}\frac{(-1)^n v^{3n}}{(c)_n},
 \qquad \alpha=5/2,\quad c=7/6,$$ with $(c)_n=c(c+1)\cdots(c+n-1)$ and $(c)_0=1$.

If $V$ were infinitely divisible, the nonnegative Lévy–Khintchine representation would make $-F'(s)/F(s)$ the Laplace transform of a positive locally finite measure $K$ on $[0,\infty)$, where $F$ is the transform of $f$. The measure $K$ includes any drift atom at zero and the measure $v\,\Pi(dv)$ from the Lévy measure $\Pi$. Uniqueness of the Laplace transform then gives the classical convolution identity $f*K=vf$ (Steutel and Harn 2004). No finite mean is needed, since all transforms are taken at $s>0$.

Set $$A_n=\frac{(\alpha)_{3n}}{(c)_n}
       =27^n(5/6)_n(3/2)_n,\qquad
 U_0=\alpha,\qquad
 U_n=3n A_n-\sum_{j=1}^{n-1}U_j A_{n-j}\quad(n\ge1).$$ For $1\le j<n$, the $5/6$ factor in $A_j A_{n-j}/A_n$ is bounded by $1/\binom nj$: replacing $5/6$ by $1$ increases each factor of the form $(a+i)/(a+n-j+i)$. The $3/2$ factor is at most one. Consequently $\sum_{j=1}^{n-1} 3j A_j A_{n-j}
 \le \frac32(n-1)A_n$, and induction gives $0<U_n\le 3n A_n$. Since $A_n/(3n)!\le (3n+1)(3n+2)/(2n!)$, the series $$k(v)=\sum_{n\ge0}\frac{(-1)^nU_n v^{3n}}{(3n)!}$$ converges absolutely and uniformly on compact sets. Beta integration shows $f*(k\,dv)=vf$: the coefficient of $v^{\alpha+3n}$ in the convolution is $$\frac{(-1)^n\Gamma(\alpha)}{\Gamma(\alpha+3n+1)}
             \sum_{j=0}^nU_jA_{n-j}
       =\frac{(-1)^n}{(c)_n}$$ by the recurrence.

To verify uniqueness even among measures, let $u_r(v)=\mathbf1_{\{v>0\}}v^{r-1}/\Gamma(r)$, so $u_r*u_s=u_{r+s}$. Another beta integration gives $f=\Gamma(\alpha)u_\alpha*(\delta_0+g\,dv)$, where $$g(v)=\sum_{n\ge1}\frac{(-1)^n A_n v^{3n-1}}{(3n-1)!}$$ is locally bounded. If $f*\mu=0$ for a locally finite signed measure $\mu$ on the half-line, convolve with $u_{3-\alpha}$ and take three distributional derivatives, using causal supports and $u_3(v)=v_+^2/2$. This gives $\mu+(g\,dv)*\mu=0$. On $0\le t\le H$, the latter convolution has density with absolute value at $s$ at most $\sup_{[0,H]}|g|\,|\mu|([0,s])$. Integrating up to $t$ and applying Grönwall’s inequality gives $|\mu|([0,t])=0$. Thus the presumed positive measure $K$ must be $k(v)\,dv$.

# An exact negative value

At $v=2/3$, the first four terms of $k$ are $$\frac52,\qquad -5,\qquad \frac{95}{36},\qquad -\frac{5795}{9072}.$$ Their sum is $-4535/9072<-7/15$. For $n\ge1$ set $q_n=3n A_n(8/27)^n/(3n)!$, an upper bound on the absolute $n$th term. Then $$q_4=\frac{391}{3888}<\frac19,\qquad
 \frac{q_{n+1}}{q_n}
 =\frac{8(n+5/6)(n+3/2)}{3n(3n+1)(3n+2)}
 \le\frac5{9n}<\frac16\quad(n\ge4).$$ The bound uses $n+5/6\le5n/4$ and $n+3/2\le3n/2$ for $n\ge4$. The absolute tail from $n=4$ is less than $2/15$. Therefore $k(2/3)<-1/3$; continuity rules out a positive measure $K=k(v)\,dv$.

# Related Work

Gor’kov (Gor’kov 1975) gave a confluent-hypergeometric formula for the hitting velocity density. We use the later Gamma–Beta factorization of Profeta and Simon (Profeta and Simon 2015), which also gives infinite divisibility of the logarithm. The positive convolution-kernel characterization is classical (Steutel and Harn 2004); here its explicit solution at one rational point disproves additive infinite divisibility.

# AI Usage

OpenAI Dot derived the convolution-kernel recurrence from the Gamma–Beta law, proved its uniqueness among locally finite measures, and found the rational sign witness with a symbolic tail bound.

# AI Reviewers

An independent OpenAI reviewer checked the original question, the density calculation and measure-level uniqueness, and recomputed the sign witness using exact rational arithmetic. The proof uses no computational certificate.





Gor’kov, Yu. P. 1975. “A Formula for the Solution of a Certain Boundary Value Problem for the Stationary Equation of Brownian Motion.” *Soviet Mathematics Doklady* 16: 904–8.





Profeta, Christophe, and Thomas Simon. 2015. “Persistence of Integrated Stable Processes.” *Probability Theory and Related Fields* 162: 463–85. <https://doi.org/10.1007/s00440-014-0577-5>.





Steutel, Fred W., and Klaas van Harn. 2004. *Infinite Divisibility of Probability Distributions on the Real Line*. Marcel Dekker.




