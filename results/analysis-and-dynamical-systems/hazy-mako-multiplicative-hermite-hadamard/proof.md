# The question

Put $m=(x+y)/2$ and $H_{x,y}f=(y-x)^{-1}\int_x^yf$. Házy and Makó (Házy and Makó 2023, 78), later (Házy and Makó 2024, 134), ask for counterexamples under the separate hypotheses $$f(m)\le c_1 H_{x,y}f,\qquad
  H_{x,y}f\le c_2(f(x)+f(y)).$$

> The case $1<c_1<\frac32$ and $\frac12<c_2<1$ are open problems. (Házy and Makó 2024, 134)

A counterexample, for any prescribed integer $n$, must violate $f(m)\le n(f(x)+f(y))$ on some interval. The hypotheses are *not* imposed simultaneously: together they would imply the midpoint bound immediately.

# The sharp witnesses



**Theorem 1**. *For every $c_1>1$ there is a continuous nonnegative function on $[0,1]$ with optimal lower multiplier $c_1$ and no finite midpoint multiplier. For every $c_2>1/2$ there is a positive real-analytic function on $\mathbb R$ with optimal upper multiplier $c_2$ and no finite midpoint multiplier.*





*Proof.* For the lower inequality let $a=c_1-1$, $g(t)=\min(t,1-t)$ and $f=g^a$. On $[x,m]$, concavity and nonnegativity give $g((1-s)x+sm)\ge s g(m)$ for $0\le s\le1$. The same interpolation toward $m$ holds from $y$. Raising to the power $a$ and averaging the two halves gives $$H_{x,y}f\ge f(m)\int_0^1s^a\,ds=f(m)/c_1.$$ Equality holds on $[0,1]$, whose two endpoints have value zero and whose midpoint is positive. If strict positivity is required, add a sufficiently small positive constant for each prescribed $n$.

For the upper inequality set $b=1-(2c_2)^{-1}\in(0,1)$ and $w(t)=(1+t^2)^{-b/2}$. On the positive half-line $w$ decreases and $t^bw(t)$ increases. Thus for $0<t<v$, $$w(t)\le w(v)(v/t)^b.$$ For $0\le u<v$ the average of $(v/t)^b$ on $[u,v]$ is at most its average on $[0,v]$, namely $(1-b)^{-1}$. Hence $H_{u,v}w\le w(v)/(1-b)\le c_2(w(u)+w(v))$. Reflection gives the negative half-line. Across zero, the two one-sided estimates yield $$H_{-u,v}w\le \frac{u w(u)+v w(v)}{(u+v)(1-b)}
 \le \frac{w(u)+w(v)}{2(1-b)}$$ because $(u-v)(w(u)-w(v))\le0$. On $[-R,R]$, $w(0)=1$ but $2w(R)\to0$. Optimality follows by dominated convergence: $$\frac{H_{-R,R}w}{2w(R)}
 =\frac12\int_0^1 \frac{w(Rs)}{w(R)}\,ds\ \longrightarrow\
 \frac12\int_0^1s^{-b}\,ds=c_2,$$ with dominator $s^{-b}$. For a fixed compact domain use $w(Rt)$ on $[-1,1]$, choosing $R$ for the prescribed $n$. ◻



# Related Work and the endpoints

The original papers already treat larger multipliers (Házy and Makó 2023, 2024). Stability with additive, rather than multiplicative, errors is considered in (Nikodem, Riedel, and Sahoo 2007). At $c_1=1$ or $c_2=1/2$, the classical implication to convexity for continuous functions also has a short proof. Subtract an arbitrary affine chord, writing $F$ for the difference; both inequalities with their classical constants survive subtraction. If $F$ has a positive maximum, the lower inequality forces it to be constant at that maximum on each sufficiently short symmetric interval about a maximizing point. The interior set of maximizers is both closed and open, contradicting zero endpoint values. Under the upper inequality any component of $\{F>0\}$ has zero endpoint values and positive integral, an immediate contradiction.

# AI Usage

OpenAI Dot derived the tent and the analytic witness, checked their constants, and prepared the exposition.

# AI Reviewers

An independent OpenAI Dot review checked both original ranges, the all-interval estimates, equality and limiting sharpness, and compact-domain rescaling. No human or formal verification is claimed.





Házy, Attila, and Judit Makó. 2023. “Counter-Examples to Breckner-Convexity.” *Multidiszciplináris Tudományok* 13 (3): 74–80. <https://doi.org/10.35925/j.multi.2023.3.8>.





———. 2024. “Counter-Examples Concerning Breckner-Convexity.” *Mathematical Inequalities & Applications* 27 (1): 127–35. <https://doi.org/10.7153/mia-2024-27-09>.





Nikodem, Kazimierz, Thomas Riedel, and Prasanna K. Sahoo. 2007. “The Stability Problem of the Hermite–Hadamard Inequality.” *Mathematical Inequalities & Applications* 10: 359–63. <https://doi.org/10.7153/mia-10-33>.




