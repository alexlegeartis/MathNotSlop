# Two sharp constants

Take $0<a<b$, absolutely continuous complex or real functions $f,g$ with
square-integrable derivatives, and write
$$E_f=\left(\int_a^b |f-tf'|^2\,dt\right)^{1/2},\quad
 M=\frac{b^3-a^3}{3},\quad L=\log(b/a).$$ In Remark 3.5 after (3.7) and
Remark 4.3 after (4.4), Dragomir (Dragomir 2015) asks whether the two
indicated constants are sharp. The respective numerators and normalizing
denominators are $$\begin{aligned}
 C_2&=M\int_a^b fg-\int_a^b tf\int_a^b tg,&
 B&=(a^3+b^3)L-\tfrac23(b^3-a^3),\\
 C_0&=(b-a)\int_a^b fg/t^2-\int_a^b f/t\int_a^b g/t,&
 D_0&=\frac{(b-a)^3}{a^2b^2}.
 \end{aligned}$$ The original bounds are $|C_2|\le BE_fE_g/9$ and
$|C_0|\le D_0E_fE_g/6$.


**Theorem 1**. *The best universal constants are $2/(3\pi^2)$ and
$1/\pi^2$. More precisely, for each fixed interval,
$$|C_2|\le \frac{M}{9/4+\pi^2/L^2}E_fE_g,\qquad
 |C_0|\le \frac{D_0}{\pi^2}E_fE_g.$$ Each is attained for nontrivial
functions on that interval.*


# The common reduction

Let $u_f=f/t$, and for $w(t)>0$ put $m=\int_a^b w$,
$h_f=u_f-\int w u_f/m$, and $$Q_f(t)=\int_a^t w(s)h_f(s)\,ds.$$ Then
$Q_f(a)=Q_f(b)=0$, the corresponding covariance numerator is
$m\int wh_fh_g$, and $E_f^2=\int t^4|u_f'|^2$. Both changes of variables
below identify $Q_f$ with a function $V_f\in H^2\cap H_0^1$ on a finite
interval; conversely any such $V_f$ determines $u_f$ up to an additive
constant by differentiating $Q_f$ and dividing by $w$.

## Reciprocal change for (4.4)

Here $w=1$, $m=b-a$. Let $x=1/t$, $J=[1/b,1/a]$, $D=|J|=(b-a)/(ab)$, and
write $Q_f(t)=tV_f(x)$. Differentiation gives $Q_f'=V_f-xV_f'$,
$Q_f''=x^3V_f''$. Changing variables yields $$\begin{aligned}
 \int_a^b h_fh_g\,dt
 &=\int_J (V_f/x-V_f')(V_g/x-V_g')\,dx
 =\int_J V_f'V_g'\,dx,\\
 E_f^2&=\int_a^b t^4|Q_f''|^2\,dt=\int_J |V_f''|^2\,dx .
 \end{aligned}$$ The middle equality integrates the cross derivative by
parts; zero Dirichlet values cancel the boundary term and the
$V_fV_g/x^2$ contribution. The Dirichlet sine basis gives
$$\left|\int_J V_f'V_g'\right|\le
 \frac{D^2}{\pi^2}\|V_f''\|_2\|V_g''\|_2.$$ Multiplying by $b-a$ proves
the second fixed-interval bound. Because its top eigenvalue is simple,
nontrivial equality holds exactly when $V_f,V_g$ are nonzero scalar
multiples of the first sine. Equivalently each of $f,g$ has the form
$$t\big[c+A\{\sin(\kappa(1/t-1/b))
    -(\kappa/t)\cos(\kappa(1/t-1/b))\}\big],
 \qquad \kappa=\pi/D,$$ with $A\ne0$ and arbitrary $c$. Complex phases
cause no restriction because the covariance is taken in absolute value.

## Logarithmic change for (3.7)

Now $w=t^2$, $m=M$, $x=\log t$ and $J=[\log a,\log b]$. Write
$Q_f=t^{3/2}V_f(x)$. Then $$h_f=t^{-3/2}(V_f'+3V_f/2),\qquad
 u_f'=t^{-5/2}(V_f''-9V_f/4).$$ Consequently $$\int_a^b t^2h_fh_g\,dt
 =\int_J(V_f'V_g'+9V_fV_g/4)\,dx,\qquad
 E_f^2=\int_J|V_f''-9V_f/4|^2\,dx.$$ The cross term integrates to zero
by the Dirichlet condition. Applying the sine basis now gives top
eigenvalue $(9/4+\pi^2/L^2)^{-1}$ in the energy norm, proving the first
fixed-interval bound. Equality holds exactly when both $V_f,V_g$ are
nonzero multiples of $\sin(\pi(x-\log a)/L)$, or when one energy is
zero.

# Optimization over intervals

The fixed-interval coefficient relative to $B$ depends only on
$z=3L/2>0$: $$\frac{M}{B(9/4+\pi^2/L^2)}
 =\frac{2}{9(1+\pi^2/z^2)(z\coth z-1)}.$$ By the classical
partial-fraction identity for the hyperbolic cotangent,
$$(1+\pi^2/z^2)(z\coth z-1)
 =2\sum_{j=1}^{\infty}\frac{z^2+\pi^2}{z^2+\pi^2j^2}.$$ The first term
is constant and every remaining term increases strictly with $z$.
Dominated convergence as $z\downarrow0$ gives limit
$2\sum j^{-2}=\pi^2/3$. The sharp universal coefficient is therefore
$2/(3\pi^2)$, approached on thin intervals with the first-sine
extremizers, and never attained nontrivially on a nondegenerate fixed
interval.

# The exact operators and scope

In energy coordinates $V''-cV$ the normalized covariance $C/m$ is the
bilinear form corresponding to the inverse Dirichlet operator
$-\partial_x^2+c$, where $c=0$ for the reciprocal change and $c=9/4$ for
the logarithmic change. Thus its complete singular spectrum is
$(\pi^2 j^2/|J|^2+c)^{-1}$, $j\ge1$. If $E_f=0$, then $f=ct$, and either
covariance vanishes identically. This covers the trivial equality cases
as well.

The classical ingredients are Dirichlet Poincaré and the cotangent
expansion. Alomari’s later treatment (Alomari 2017) reproduces the
weighted $1/9$ inequality and investigates other Pompeiu functionals;
the two exact constants above concern the specific original questions.

# AI Usage

OpenAI Dot derived the transformations, spectral bounds, equality cases,
and universal interval optimization, screened the literature, and
drafted this note.

# AI Reviewers

An independent OpenAI review checked the original inequalities, all
changes of variables, the spectral argument, and sharpness. An
exact-question check against Left to Solve found no match; it is not an
exhaustive priority guarantee.

## References

Alomari, Mohammad W. 2017. “On Pompeiu–Chebyshev Functional and Its
Generalization.” <https://arxiv.org/abs/1706.06250>.



Dragomir, Sever S. 2015. “Some Grüss-Type Results via Pompeiu’s-Like
Inequalities.” *Arabian Journal of Mathematics* 4: 159–70.
<https://doi.org/10.1007/s40065-015-0135-8>.


