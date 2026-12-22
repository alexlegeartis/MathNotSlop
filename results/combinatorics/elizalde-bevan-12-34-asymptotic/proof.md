#### Original questions.

An occurrence of $12\text{--}34$ consists of two disjoint adjacent ascents whose four entries are increasing in their order of appearance. Elizalde (Elizalde 2006, sec. 5, p. 8 of arXiv v1) sought an exact generating function for its avoiders and obtained lower and upper bounds. Bevan, Cheon and Kitaev (Bevan, Cheon, and Kitaev 2025, Conjecture 14), after deriving recurrences, conjectured that the count is asymptotic to $A(\log 4)^{-n}\mu^{n^{1/3}}n^\beta n!$. Their values for $A,\mu,\beta$ were numerical estimates.



**Theorem 1**. *Let $a_n$ count the avoiders on $[n]$, including $a_0=1$. Their exponential generating function is the analytic germ $$G(z)=\sum_{n\ge0}a_n\frac{z^n}{n!}
=\exp\left(\frac z2+\frac12\int_1^{e^z}
\frac{du}{e^{-z}u^2-u+1}\right).$$ Write $r=\log 4$ and $\lambda=\pi/\sqrt r$. Then $$a_n\sim
\frac{2e^{-3}(\lambda/2)^{1/3}}{\sqrt{3\pi}}\,
n!\,r^{-n}n^{-5/6}
\exp\!\left(3(\lambda/2)^{2/3}n^{1/3}\right).$$ In particular, $A=0.03570604\ldots$, $\mu=37.92669385\ldots$, and $\beta=-5/6$.*



#### The generating function.

Represent a permutation by the relative ranks of independent uniform draws on $[0,1]$. For a partial sequence avoiding the pattern, let $x$ be its last value and $b$ the least upper endpoint of any ascent so far, or $1$ if there is no ascent. Appending $y<x$ keeps $b$. Appending $y>x$ is legal exactly when $x\le b$, and updates $b$ to $\min(b,y)$. The inequality is non-strict: an old ascent ending at $x$ overlaps the new ascent and cannot form the pattern with it.

Let $F(x,b)$ be the series in $z$ whose coefficient of $z^m$ is the probability that $m$ further draws are legal from this state. Coefficients lie in $[0,1]$; work first near $z=0$. The append rule gives $$F(x,b)=1+z\int_0^x F(y,b)\,dy+
z\mathbf 1_{x\le b}\left(\int_x^b F(y,y)\,dy+\int_b^1F(y,b)\,dy\right).$$ Put $D(b)=F(b,b)$ and $J(b)=1+z\int_0^b F(y,b)\,dy$. For $x>b$, $F_x=zF$, so $F(x,b)=e^{z(x-b)}J(b)$. The displayed equation at $x=b$ therefore gives $D(b)=e^{z(1-b)}J(b)$, also for $b=1$. For $x\le b$, the equation gives $F_x=z(F-D(x))$ almost everywhere and hence $$F(x,b)=e^{z(x-b)}D(b)+z\int_x^b e^{z(x-y)}D(y)\,dy .$$ Integrating this expression in $x$ and substituting for $J(b)$ shows $$H_z(b)D(b)=1+z\int_0^b(1-e^{-zt})D(t)\,dt,
\qquad H_z(b)=e^{z(b-1)}-1+e^{-zb}.$$ It follows from the linear differential equation for $H_zD$ that $D(b)=H_z(b)^{-1}\exp\bigl(z\int_0^b(1-e^{-zt})/H_z(t)\,dt\bigr)$. The starting state is $x=b=1$, since the first draw is always a descent from the sentinel and leaves $b=1$. Thus $G(z)=D(1)$. Substituting $u=e^{zt}$ gives $$\log G(z)=z+\int_1^{e^z}\frac{u-1}{uQ(u)}\,du,\qquad
Q(u)=e^{-z}u^2-u+1 .$$ The integrand is $-1/u+e^{-z}u/Q(u)$, and $Q(1)=e^{-z}$, $Q(e^z)=1$. Integrating the logarithmic derivatives proves the formula for $G$.

#### The dominant singularity.

The identity $$e^zH_z(t)=1-(e^{zt}-1)(e^{z(1-t)}-1)$$ shows that $H_z(t)\ne0$ on $|z|\le r$ except at $z=r,t=1/2$. Indeed the product has modulus at most $(e^{rt}-1)(e^{r(1-t)}-1)\le1$, with unique equality in the last inequality at $t=1/2$ by strict log-concavity; equality in the power-series triangle inequality also forces $z=r$. The endpoints $t=0,1$ have no zeros. Therefore the formula for $D(1)$ continues analytically throughout $|z|<r$ and stays bounded on compact closed arcs away from $r$.

For real $z<r$ near $r$, put $a=e^{-z}$ and $\Delta=4a-1$. The integral formula gives $$\log G(z)=\frac z2+
\frac{\arctan(1/\sqrt\Delta)+
      \arctan((1-2a)/\sqrt\Delta)}{\sqrt\Delta}.$$ With the square root positive on the real approach, rewrite the large-argument arctangents using their reciprocals. The small-argument Taylor series continue the formula near $r$ in the right half-sector of $r-z$, uniformly giving $$\log G(z)=\log 2-3+\frac{\pi}{\sqrt{r-z}}
+O\!\left(\sqrt{|r-z|}\right).$$ Here the constant $-3$ comes from $-1-1/(1-2a)$ at $a=1/4$, and $\Delta=e^{r-z}-1$.

#### Coefficient asymptotics.

Apply Cauchy’s formula to $G(rw)$ at radius $1-t$, where $t=(\lambda/(2n))^{2/3}$. Write $w=(1-t)e^{i\theta}$. On $|\theta|\le t^{6/5}$, the Taylor expansion of $\lambda(1-w)^{-1/2}-in\theta$ has constant term $\lambda/\sqrt t$, linear term $-int\theta=o(1)$, and quadratic term $-B\theta^2/2$, with $B\sim(3\lambda/4)t^{-5/2}$. The cubic remainder is $O(t^{-7/2}|\theta|^3)=o(1)$ uniformly. The remainder in the expansion of $\log G$ is also $o(1)$ there. Since $\sqrt B\,t^{6/5}\to\infty$, the normalized central integral contributes $$\frac{2e^{-3}}{\sqrt{2\pi B}}\,(1-t)^{-n}e^{\lambda/\sqrt t}(1+o(1)).$$ For the remaining angles near zero, $|1-(1-t)e^{i\theta}|^2\ge t^2+c\theta^2$ with some $c>0$. It follows that $\Re\bigl(\lambda(1-w)^{-1/2}\bigr)$ is less than $\lambda/\sqrt t$ by at least a constant times $t^{-1/10}$ when $|\theta|\ge t^{6/5}$; indeed its gap is bounded below by a constant times $t^{-1/2}\min(\theta^2/t^2,1)$. These arcs are negligible, as are the bounded arcs away from $w=1$. Finally, $nt^2\to0$, $B\sim3n/(2t)$, and $\lambda/\sqrt t+nt=3(\lambda/2)^{2/3}n^{1/3}$. Restoring $r^{-n}n!$ proves the stated asymptotic.

# Related Work

Elizalde’s bounds gave a starting estimate for this avoidance class. Bevan, Cheon and Kitaev derived recurrences and numerical asymptotic predictions; their bijection gives the corresponding poset enumeration. The explicit generating function and its saddle-point analysis above supply the previously conjectured equivalent.

# AI Usage

An OpenAI research agent derived the continuous append-state equation, evaluated its generating function, and proved the asymptotic by a saddle-point estimate. Its formal power-series coefficients through $n=13$ were checked exactly against OEIS A113226.

# AI Reviewers

A separate OpenAI reviewer independently checked the overlap condition, the diagonal boundary, the generating-function integration, and the full saddle estimate including its prefactor.





Bevan, David, Gi-Sang Cheon, and Sergey Kitaev. 2025. “On Naturally Labelled Posets and Permutations Avoiding 12–34.” *European Journal of Combinatorics* 126: 104117. <https://doi.org/10.1016/j.ejc.2024.104117>.





Elizalde, Sergi. 2006. “Asymptotic Enumeration of Permutations Avoiding Generalized Patterns.” *Advances in Applied Mathematics* 36: 138–55. <https://doi.org/10.1016/j.aam.2005.05.006>.




