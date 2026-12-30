# Counting Permutations Avoiding 12–34 (2004)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

Originally posted 22 December 2026.

## Abstract

An explicit exponential generating function for permutations avoiding the vincular pattern $12\text{--}34$ follows from an integral equation in the last value and the smallest ascent top. Its dominant singularity yields the full multiplicative asymptotic with exact constants, and the bijection of Bevan, Cheon and Kitaev transfers it to naturally labelled $\{3,2+2\}$-free posets. The enumeration question of Elizalde and the asymptotic conjectures of Bevan, Cheon and Kitaev were already resolved in preprints by He (3 December 2026) and Denktaş (19 December 2026). This note presents an alternative integral-equation proof.

#### Original questions.

An occurrence of $12\text{--}34$ consists of two disjoint adjacent ascents whose four entries are increasing in their order of appearance. Elizalde established lower and upper bounds in his 2004 thesis and 2005 preprint (published in 2006). In his thesis he wrote:

> Ideally we would like to use this decomposition to find a generating function for the numbers $\alpha_n(12\text{--}34)$.

[Elizalde's 2004 thesis, §7.2.1, p. 141](https://upcommons.upc.edu/server/api/core/bitstreams/e6018826-1a67-4151-a494-21db07781c33/content#page=147); repeated in [arXiv:math/0505254v1, §5, p. 8](https://arxiv.org/pdf/math/0505254v1#page=8).

Bevan, Cheon and Kitaev, after deriving recurrences, conjectured:

> The asymptotic number of $12\text{--}34$-avoiders is given by
> $$
> |\mathrm{Av}_n(12\text{--}34)|\sim
> A\cdot(\log 4)^{-n}\cdot\mu^{n^{1/3}}\cdot n^\beta\cdot n!,
> $$

[Conjecture 14, arXiv:2311.08023v1, p. 15](https://arxiv.org/pdf/2311.08023v1#page=15); [published p. 14](https://pure.strath.ac.uk/ws/portalfiles/portal/256336418/Bevan-etal-EJC-2025-naturally-labelled-posets-and-permutations-avoiding-12-34.pdf#page=14). Their constants $A,\mu,\beta$ were numerical estimates; Conjecture 13 separately asks for the exact factorial-normalized exponential rate. The following theorem gives the generating function and the full equivalent. Both had been established before this note appeared.

**Theorem 1**. *Let $a_n$ count the avoiders on $[n]$, including $a_0=1$. Their exponential generating function is the analytic germ $$G(z)=\sum_{n\ge0}a_n\frac{z^n}{n!}
=\exp\left(\frac z2+\frac12\int_1^{e^z}
\frac{du}{e^{-z}u^2-u+1}\right).$$ Write $r=\log 4$ and $\lambda=\pi/\sqrt r$. Then $$a_n\sim
\frac{2e^{-3}(\lambda/2)^{1/3}}{\sqrt{3\pi}}\,
n!\,r^{-n}n^{-5/6}
\exp\!\left(3(\lambda/2)^{2/3}n^{1/3}\right).$$ In particular, $A=0.03570604\ldots$, $\mu=37.92669385\ldots$, and $\beta=-5/6$.*



#### The generating function.

Represent a permutation by the relative ranks of independent uniform draws on $[0,1]$. The state consisting of the last entry and the smallest ascent top, with an extra sentinel for a decreasing permutation, is the state used by [Bevan, Cheon and Kitaev, Proposition 11](https://arxiv.org/pdf/2311.08023v1#page=11). Use its continuous-valued version: for a partial sequence avoiding the pattern, let $x$ be its last value and $b$ the least upper endpoint of any ascent so far, or $1$ if there is no ascent. Appending $y<x$ keeps $b$. Appending $y>x$ is legal exactly when $x\le b$, and updates $b$ to $\min(b,y)$. The inequality is non-strict: an old ascent ending at $x$ overlaps the new ascent and cannot form the pattern with it.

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

Elizalde's [2004 thesis, §7.2.1](https://upcommons.upc.edu/server/api/core/bitstreams/e6018826-1a67-4151-a494-21db07781c33/content#page=147) and [2005 preprint, §5, Proposition 5.1](https://arxiv.org/pdf/math/0505254v1#page=8) used a record-smallest ascent-top decomposition to obtain coefficientwise bounds. His separate question about whether the factorial-normalized $n$-th root tends to zero (2005 preprint, §7) was already answered negatively by [Cooper, Lundberg and Nagle (2013), Theorem 5](https://doi.org/10.37236/2692), who give on odd $n$ the lower bound $(1/2-o(1))^n n!$. [Ferraz de Andrade, Lundberg and Nagle (2015), Corollary 1.4](https://arxiv.org/pdf/1403.0691v1) proved the normalized exponential rate $1/\log4$ for simultaneous avoidance of $21\text{--}34$ and $34\text{--}21$. Together with the Wilf-equivalence, this provides the lower bound in [Bevan, Cheon and Kitaev's Proposition 12](https://arxiv.org/pdf/2311.08023v1#page=13). Their Proposition 11 gives exactly the discrete version of the two-variable append state used here; Proposition 10 provides the poset bijection.

[He (3 December 2026), Theorem 1, eqs. (2)–(3), Theorem 2, eq. (9), and Corollary 3](https://worldresearchstate.com/research/papers/WRS-P001868/v/1/paper.pdf) posted an exact solution of the enumeration and both asymptotic conjectures. He retains the predecessor constraint between successive record-smallest ascent tops and factors the internal-block weight into a term depending only on the current record and a term depending only on the next. His generating function can be written
$$
\log G(z)=\frac z2+\frac{z e^z}{2}
 \int_0^1\frac{dt}{e^{zt}+e^{z(1-t)}-e^z}.
$$
The substitution $u=e^{zt}$ gives the formula of Theorem 1 above. His singular expansion and Gaussian saddle give the same entire equivalent, including the constant and the power $-5/6$.

A further preprint by [Denktaş (19 December 2026), Theorem 1, §§2–4](https://doi.org/10.5281/zenodo.25424492), gives a reversible labelled-piece decomposition and the same exact generating function and asymptotic. It uses a more general marked generating function for $12\text{--}\sigma$ with consecutive $\sigma$, and also gives an ascent limit theorem. Those extensions are not treated here.

Both preprints precede the original posting of this note on 22 December 2026. The contribution retained here is the alternative continuous-state integral equation and its direct evaluation, followed by a saddle-point proof of the already established equivalent, rather than a first resolution of the original questions.

# AI Usage

An OpenAI research agent derived the continuous version of the known append-state recurrence, evaluated its generating function, and proved the asymptotic by a saddle-point estimate. Its formal power-series coefficients through $n=13$ were checked exactly against OEIS A113226.

# AI Reviewers

A separate OpenAI reviewer independently checked the overlap condition, the diagonal boundary, the generating-function integration, and the full saddle estimate including its prefactor. A subsequent separate review identified and checked the earlier exact solutions of He and Denktaş; their priority is credited above.


## References

1. S. Elizalde Torrent. [Consecutive patterns and statistics on restricted permutations](https://hdl.handle.net/10803/5839). PhD thesis, Universitat Politècnica de Catalunya, 2004.
2. S. Elizalde. Asymptotic enumeration of permutations avoiding generalized patterns. *Adv. Appl. Math.*, 36:138–155, 2006. [doi:10.1016/j.aam.2005.05.006](https://doi.org/10.1016/j.aam.2005.05.006); [arXiv:math/0505254v1](https://arxiv.org/abs/math/0505254v1).
3. J. Cooper, E. Lundberg and B. Nagle. Generalized pattern frequency in large permutations. *Electron. J. Combin.*, 20(1):P28, 2013. [doi:10.37236/2692](https://doi.org/10.37236/2692).
4. R. Ferraz de Andrade, E. Lundberg and B. Nagle. Asymptotics of the extremal excedance set statistic. *European J. Combin.*, 46:75–88, 2015. [doi:10.1016/j.ejc.2014.11.008](https://doi.org/10.1016/j.ejc.2014.11.008); [arXiv:1403.0691v1](https://arxiv.org/abs/1403.0691v1).
5. D. Bevan, G.-S. Cheon and S. Kitaev. On naturally labelled posets and permutations avoiding 12–34. *European J. Combin.*, 126:104117, 2025. [doi:10.1016/j.ejc.2024.104117](https://doi.org/10.1016/j.ejc.2024.104117); [arXiv:2311.08023v1](https://arxiv.org/abs/2311.08023v1).
6. Z. He. [Exact enumeration and multiplicative asymptotics for 12-34 avoiders](https://worldresearchstate.com/research/papers/WRS-P001868/v/1/). WRS-P001868-v1, 3 December 2026.
7. K. B. Denktaş. Exact enumeration and asymptotics for 12–34 avoidance. Preprint, version 1.0.1, 19 December 2026. [doi:10.5281/zenodo.25424492](https://doi.org/10.5281/zenodo.25424492).
