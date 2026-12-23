# Original question

Házy and Makó (Házy and Makó 2023, 2024) ask for counterexamples for the two open intervals of coefficients. Their inequalities for all $a<b$ are $$f\bigl((a+b)/2\bigr)\leq \frac{c_1}{b-a}\int_a^b f(x)\,dx,$$ $$\frac{1}{b-a}\int_a^b f(x)\,dx\leq c_2\bigl(f(a)+f(b)\bigr).$$

> “The case $1<c_1<3/2$ and $1/2<c_2<1$ are open problems. We suspect that, counter-examples can be constructed in also these cases.” *Házy and Makó (2023), p. 78; 2024 restatement, p. 134.*

In each case the test is whether that inequality alone forces the midpoint inequality $f((a+b)/2)\le n(f(a)+f(b))$, with the prescribed $n\in\mathbb N$ from the preceding examples. We treat both ranges, separately.

#### Lower inequality.

For $c_1>1$, choose $0<p\le c_1-1$ and put $g(x)=x(1-x)$, $f(x)=g(x)^p$ on $[0,1]$. For $a<b$, write $m=(a+b)/2$ and $r=(b-a)/2$. Concavity and nonnegativity give $$g(m+ru)\ge (1-|u|)g(m)\qquad(-1\le u\le1),$$ by interpolating between $m$ and the endpoint on the corresponding side. Raising to $p$ and integrating yields $$\frac{1}{b-a}\int_a^b f(x)\,dx
 \ge \frac{f(m)}2\int_{-1}^1(1-|u|)^p\,du
 =\frac{f(m)}{1+p}.$$ Yet $f(0)=f(1)=0<f(1/2)$, so no finite midpoint factor works.

#### Upper inequality.

For $c_2>1/2$ choose $0<p<1-1/(2c_2)$. For $\varepsilon>0$ put $h(t)=(t+\varepsilon)^{-p}$ for $t\ge0$, and $f_\varepsilon(x)=h(|x|)$ on $\mathbb R$. On intervals on either side of zero, convexity gives the upper inequality with coefficient $1/2$. For $a>0$ and $0<t\le a$, the estimate $t+\varepsilon\ge (a+\varepsilon)t/a$ gives $$\int_0^a h(t)\,dt\le \frac{a h(a)}{1-p}.$$ The same bound with $a=0$ reads $0\le0$. On an interval $[-a,b]$, $a,b\ge0$, $a+b>0$, it follows that $$\frac{1}{a+b}\int_{-a}^b f_\varepsilon(x)\,dx
 \le \frac{a h(a)+b h(b)}{(a+b)(1-p)}
 \le \frac{h(a)+h(b)}{2(1-p)}
 \le c_2\bigl(h(a)+h(b)\bigr).$$ The middle inequality is equivalent to $(a-b)(h(a)-h(b))\le0$, which holds because $h$ decreases. This covers all intervals. The midpoint-to-endpoint-sum ratio on $[-R,R]$ is $$\frac{f_\varepsilon(0)}{f_\varepsilon(-R)+f_\varepsilon(R)}
 =\frac12\left(\frac{R+\varepsilon}{\varepsilon}\right)^p .$$ On $[-1,1]$ this exceeds any prescribed $n$ for suitable $\varepsilon>0$, with $R=1$. On $\mathbb R$ a single $f_\varepsilon$ with any fixed $\varepsilon>0$ defeats every finite factor by taking $R\to\infty$.

#### Related work and scope.

Házy and Makó’s examples at $c_1=3/2$ and $c_2=1$ use the quadratic $x(1-x)$ and a shifted logarithm, respectively. Their logarithmic example uses the additive stability counterexample of Nikodem, Riedel and Sahoo (Nikodem, Riedel, and Sahoo 2007). That work studies fixed additive error, not the multiplicative ranges treated here. We do not assert that a single function satisfies both displayed integral inequalities and defeats a finite midpoint factor.

# AI Usage

OpenAI Dot constructed the powers of the nonnegative quadratic and the inverse-power family, and derived the interval estimates that cover both open ranges.

# AI Reviewers

A separate OpenAI research agent checked the published question and its preceding examples, verified the lower and upper estimates on all intervals, distinguished the earlier additive result, and identified the extension to a single counterexample on the whole real line.





Házy, Attila, and Judit Makó. 2023. “Counter-Examples to Breckner-Convexity.” *Multidiszciplináris Tudományok* 13 (3): 74–80. <https://doi.org/10.35925/j.multi.2023.3.8>.





———. 2024. “Counter-Examples Concerning Breckner-Convexity.” *Math. Inequal. Appl.* 27 (1): 127–35. <https://doi.org/10.7153/mia-2024-27-09>.





Nikodem, Kazimierz, Thomas Riedel, and Prasanna K. Sahoo. 2007. “The Stability Problem of the Hermite–Hadamard Inequality.” *Math. Inequal. Appl.* 10 (2): 359–63. <https://doi.org/10.7153/mia-10-33>.




