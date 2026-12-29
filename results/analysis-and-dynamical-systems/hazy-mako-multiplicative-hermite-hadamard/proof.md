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

# Related Work

Házy and Makó’s examples at $c_1=3/2$ and $c_2=1$ use the quadratic $x(1-x)$ and a shifted logarithm, respectively ([2023](https://doi.org/10.35925/j.multi.2023.3.8), [2024](https://doi.org/10.7153/mia-2024-27-09)). In fact, earlier results already yield the existence of counterexamples in both ranges of their question.

For a nonnegative continuous concave function $g$ on a compact interval $I=[x,y]$, write $H_{x,y}h=(y-x)^{-1}\int_x^y h(t)\,dt$ and $\|g\|_r=(H_{x,y}(g^r))^{1/r}$. The classical Favard–Berwald inequality, as stated by [Heinig and Maligranda (1995), Eq. (1.1), p. 133](https://doi.org/10.4064/sm-116-2-133-165), gives
$
(q+1)^{1/q}\|g\|_q\le(a+1)^{1/a}\|g\|_a,\qquad 0<a<q.
$

Letting $q\to\infty$, and using $g(m)\le\|g\|_\infty$ for $m=(x+y)/2$, gives
$
g(m)^a\le(a+1)H_{x,y}(g^a).
$

Thus $g(t)=t(1-t)$ on $[0,1]$ and $a=c_1-1>0$ already give a counterexample to every finite midpoint factor under the lower inequality.

For the upper inequality, [Nikodem, Riedel and Sahoo (2007), Counterexample 2, pp. 361–362, Eq. (2.3)](https://files.ele-math.com/articles/mia-10-33.pdf#page=3) construct, for each positive integer $n$, a continuous nonnegative $g_n$ on $[-1,1]$ with $g_n(\pm1)=0$, $g_n(0)=n$, and
$
H_{x,y}g_n\le\tfrac12(g_n(x)+g_n(y))+1.
$

If $c_2>1/2$, choose $B\ge(2c_2-1)^{-1}$ and put $f=g_n+B$. Since $f(x)+f(y)\ge2B$,
$
\begin{aligned}
H_{x,y}f&\le\tfrac12(f(x)+f(y))+1\\
&\le c_2(f(x)+f(y)).
\end{aligned}
$

For any prescribed finite midpoint multiplier $M>0$, choosing $n>(2M-1)B$ gives $f(0)=n+B>M(f(-1)+f(1))$. The earlier additive example therefore implies the entire upper multiplicative range. The 2024 paper’s Theorem 8, p. 133, already uses that example with a fixed shift; the argument here makes the dependence of the shift on the prescribed multiplier explicit.

The tent witness above realizes the classical Favard–Berwald extremal constant. The positive analytic whole-line witness and its optimal upper multiplier give additional explicit features, rather than a new resolution of the original existence question. No claim of priority for these features is made.

# The classical endpoints

At $c_1=1$ or $c_2=1/2$, the classical implication to convexity for continuous functions (recalled by [Nikodem, Riedel and Sahoo (2007), p. 359](https://doi.org/10.7153/mia-10-33)) also has a short proof. Subtract an arbitrary affine chord, writing $F$ for the difference; both inequalities with their classical constants survive subtraction. If $F$ has a positive maximum, the lower inequality forces it to be constant at that maximum on each sufficiently short symmetric interval about a maximizing point. The interior set of maximizers is both closed and open, contradicting zero endpoint values. Under the upper inequality any component of $\{F>0\}$ has zero endpoint values and positive integral, an immediate contradiction.

# AI Usage

OpenAI Dot derived the tent and the analytic witness, checked their constants, and prepared the exposition.

# AI Reviewers

An independent OpenAI Dot review checked both original ranges, the all-interval estimates, equality and limiting sharpness, and compact-domain rescaling. No human or formal verification is claimed.

A further independent priority review on 29 December 2026 identified the direct Favard–Berwald and shifted Nikodem–Riedel–Sahoo implications, and verified the attribution correction without finding a mathematical defect in the witnesses.

# References

Heinig, Hans, and Lech Maligranda. 1995. “Weighted Inequalities for Monotone and Concave Functions.” *Studia Mathematica* 116 (2): 133–165. <https://doi.org/10.4064/sm-116-2-133-165>.

Házy, Attila, and Judit Makó. 2023. “Counter-Examples to Breckner-Convexity.” *Multidiszciplináris Tudományok* 13 (3): 74–80. <https://doi.org/10.35925/j.multi.2023.3.8>.

———. 2024. “Counter-Examples Concerning Breckner-Convexity.” *Mathematical Inequalities & Applications* 27 (1): 127–35. <https://doi.org/10.7153/mia-2024-27-09>.

Nikodem, Kazimierz, Thomas Riedel, and Prasanna K. Sahoo. 2007. “The Stability Problem of the Hermite–Hadamard Inequality.” *Mathematical Inequalities & Applications* 10 (2): 359–63. <https://doi.org/10.7153/mia-10-33>.
