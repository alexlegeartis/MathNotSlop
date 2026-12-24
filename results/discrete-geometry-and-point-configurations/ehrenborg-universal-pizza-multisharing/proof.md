# Proof

## Questions and theorem

 The first two open
questions in Section 4 of Ehrenborg et al. [@ee] concern several shares
in odd dimensions and numbers of shares not powers of two. Their
construction is a fixed central hyperplane arrangement with an
assignment of its chambers, giving equal shares for every ball
containing the origin. We use this universal meaning throughout. We make
no claim about arrangements whose cuts can depend on the ball, or the
separate dissection-proof question.

::: theorem
**Theorem 1**. *A fixed measurable conical partition of $\mathbb R^n$
giving $m$ equal-volume shares of every ball containing the origin
exists precisely as follows:*

-   *If $n$ is even and $n\ge2$, every $m\ge1$ is possible.*

-   *If $n$ is odd and $n\ge3$, exactly $m=1,2$ are possible.*

-   *If $n=1$, only $m=1$ is possible.*

*All affirmative cases admit a finite central hyperplane arrangement.*
:::

The planar case and two-person constructions are
known [@ee; @emr; @brailov]. The obstruction for odd dimensions and the
construction for arbitrary $m$ in all even dimensions are the new
conclusions. ## Translated-ball moments


Write $E_j$ for a class on the unit sphere and $F=1_{E_j}-1/m$ for its
contrast. We may scale a ball to radius one. For center $a=rv$, $|v|=1$,
$0\le r<1$, its radial endpoint in direction $u$ is
$$\rho_a(u)=a\cdot u+\sqrt{1-r^2+(a\cdot u)^2}.$$ Writing
$z=r/\sqrt{1-r^2}$, radial integration yields
$$\int_{B(a,1)}F(x/|x|)\,dx
 =\frac{(1-r^2)^{n/2}}n
 \int_{S^{n-1}} F(u)G_n(zv\cdot u)\,d\sigma(u),
 \qquad G_n(t)=e^{n\operatorname{arsinh}t}.$$ Here $\sigma$ is ordinary
surface measure. Expand $G_n(t)=\sum_{k\ge0}c_kt^k$ near zero. The
equation $$(1+t^2)G_n''+tG_n'-n^2G_n=0$$ gives $$c_0=1,\quad c_1=n,\quad
 c_{k+2}=\frac{n^2-k^2}{(k+2)(k+1)}c_k.$$ If $n$ is odd, every even
coefficient is nonzero, while odd coefficients are nonzero exactly
through degree $n$. If $n$ is even, every odd coefficient is nonzero and
even coefficients stop at degree $n$.

An identically zero ball integral implies, by analytic uniqueness for
small $z$ (uniform convergence on the sphere),
$$\int F(u)(v\cdot u)^k\,d\sigma(u)=0
 \quad\text{for all }v\in S^{n-1},\ c_k\ne0.$$ Pure directional powers
span the homogeneous polynomials of degree $k$, by polarization. When
$n$ is odd, all even polynomial moments vanish, so the even part of $F$
is zero a.e.: continuous even functions are uniformly approximable by
even polynomials on the sphere, using Stone--Weierstrass and antipodal
averaging. When $n$ is even, the odd part vanishes instead. We obtain
the exact characterization:

-   For odd $n$, $F$ must be odd a.e. and all odd homogeneous polynomial
    moments of degrees at most $n$ must vanish.

-   For even $n$, $F$ must be even a.e. and all even homogeneous moments
    of degrees at most $n$ must vanish, including degree zero.

Conversely the indicated parity part of $G_n$ is a polynomial of degree
$n$ (the recurrence, followed by analytic continuation on the real
line). Under the stated conditions the integral against it vanishes and
the opposite parity does not contribute. This proves sufficiency for
$|a|<1$ and, by continuity of ball integrals of bounded functions, for
$|a|=1$. ## Odd-dimensional obstruction

 For
odd $n$ a universal partition must satisfy
$$1_{E_j}(u)+1_{E_j}(-u)=2/m\quad\text{a.e.}$$ The left side is
integer-valued, so $m=1$ or $m=2$. In dimension one the odd degree-one
moment condition on the two-point sphere rules out the latter. This
obstruction is not restricted to hyperplane arrangements. -2.8ex -0.8ex
-.2ex 1.45ex .2exConstructions Let $n\ge2$, fix a coordinate two-plane
and its azimuth $\theta$, and take an even integer $k>n$. For even $n$,
divide azimuth into $mk$ equal intervals and color them cyclically by
their indices modulo $m$. Every color is invariant under rotation by
$2\pi/k$, and under antipode since $k$ is even. Its angular average is
$1/m$. For any polynomial $p$ of degree at most $n$, averaging its
restriction along a planar rotation orbit over the group of order $k$
equals the full azimuthal average $\bar p$: all nonzero frequencies have
magnitude at most $n$. By invariance of each contrast and surface
measure, $$\int Fp\,d\sigma=\int F\bar p\,d\sigma=0.$$ The
characterization proves universal equality. The $mk$ rays pair into
$mk/2$ central hyperplanes, the planar dihedral arrangement extended
along the complementary coordinates. Adding the $n-2$ complementary
coordinate hyperplanes makes the arrangement essential, without changing
colors. Thus every color has the same number of full chambers of
$I_2(mk/2)\times A_1^{n-2}$.

For odd $n\ge3$ use the two classes with sign
$$s(u)=\operatorname{sign}(\sin(k\theta))\operatorname{sign}(u_3),$$
where coordinate three is orthogonal to the chosen plane. The contrasts
$\pm s/2$ are odd, rotation-invariant under $2\pi/k$, and have zero
angular average. The same polynomial argument applies, giving two
shares. The finite arrangement $I_2(k)\times A_1^{n-2}$ suffices.
Boundaries have measure zero. This supplies an elementary alternative to
the known two-share theorem. -2.8ex -0.8ex -.2ex 1.45ex .2exEven
adaptive grouping does not help with fixed cuts Fix any finite central
arrangement in odd $n\ge3$. There are only finitely many ways to group
its chambers into $m\ge3$ classes. For each grouping, each contrast ball
integral is a real-analytic function of the center $a$ on the open unit
ball: the radicand in the radial endpoint is bounded below on compact
subsets and the local analytic expansions are uniform in $u$. The
obstruction shows at least one contrast is not identically zero. Its
zero set is nowhere dense and Lebesgue null. The union over the finitely
many groupings has the same properties. Thus for generic offsets even
choosing a grouping after seeing the center cannot give $m\ge3$ equal
shares of a fixed arrangement. This is not an obstruction to adapting
the geometry of the cuts.

#### Scope.

Both first questions are answered in the fixed universal setting of the
source. Prior planar arbitrary sharing and higher-dimensional two-color
pizza results, including the four-person example in dimension four, are
explicitly credited; no dissection proof is claimed.

#### AI Usage.

OpenAI Dot developed the translated-ball harmonic argument and the
constructions.

#### AI Reviewers.

Independent mathematical and primary-source review verified the
recurrence, parity, moment characterization, and fixed-arrangement
scope.
