# A counterexample to the multivariate Landau–Kolmogorov conjecture (2000)

## Question and theorem

[Ditzian (2000), p. 17, Conjecture (B)](https://files.ele-math.com/articles/mia-03-02.pdf#page=3) proposed that the sharp constant \(C_d(n,k,\infty)\) in
\[
\|\partial_{\xi_1}\cdots\partial_{\xi_k}f\|_\infty
\le C_d(n,k,\infty)\|\Delta^nf\|_\infty^{k/(2n)}
\|f\|_\infty^{1-k/(2n)}
\]
equals the sharp one-dimensional constant \(K(2n,k,L_\infty(\mathbb R))\), for \(0<k<2n\) and unit directions \(\xi_i\). On [p. 18](https://files.ele-math.com/articles/mia-03-02.pdf#page=4) he further conjectured a constant independent of the dimension, derivative orders and \(1\le p\le\infty\). We refute both using smooth bounded real-valued functions.

**Theorem.** For all sufficiently large \(n\), \(C_4(n,2n-1,\infty)>K(2n,2n-1,L_\infty(\mathbb R))\), even for a repeated derivative in one coordinate. Also, for each integer \(M\ge1\) and \(0<\varepsilon<1\), if \(D\ge200M^2/\varepsilon\) is an integer, then
\[
\liminf_{n\to\infty}C_{D+1}(n,2n-1,\infty)
\ge(1-\varepsilon)\sum_{m=1}^M\frac1m.
\]
Thus no uniform constant is possible. No conclusion in dimensions two or three or optimal multivariate constants is claimed.

## 1. Gaussian transfer

Write \(d=D+1\), with one coordinate \(x\) and \(D\) transverse coordinates \(y\). Let \(P_s\) be Gaussian convolution with density
\[
G_s(y)=(4\pi s)^{-D/2}e^{-|y|^2/(4s)},\quad s>0,
\]
and \(P_0b=b\). Take a finite real sine sum \(g(x,y)=\sum_{m=1}^M b_m(y)\sin(mx)\) with supremum norm at most one. Assume its coefficients are smooth and bounded along with all derivatives. Define
\[
u_{n,m}(y)=\frac1{(n-1)!}\int_0^\infty t^{n-1}e^{-m^2t}(P_{t/n}b_m)(y)\,dt.
\]
The integral and its derivatives converge by boundedness and Gaussian averaging. Integrating the heat equation shows that \(Rb=\int_0^\infty e^{-m^2t}P_{t/n}b\,dt\) satisfies \((m^2-\Delta_y/n)Rb=b\), with endpoint terms \(b\) at zero and zero at infinity. Gaussian convolution and Fubini yield \(R^n b=u_{n,m}\), because the volume of the simplex of \(n\) positive times of total \(t\) is \(t^{n-1}/(n-1)!\) in the iterated integration. Thus
\[
(m^2-\Delta_y/n)^n u_{n,m}=b_m,\qquad
\|u_{n,m}\|_\infty\le m^{-2n}\|b_m\|_\infty.
\]
Let \(f_n(x,z)=\sum_{m=1}^M u_{n,m}(z/\sqrt n)\sin(mx)\) on \(\mathbb R^{D+1}\). Then \(\Delta^n f_n(x,z)=(-1)^n g(x,z/\sqrt n)\) and \(\|f_n\|_\infty\le A=\max(1,\sum_m\|b_m\|_\infty)\) independently of \(n\). In particular \(\|\Delta^nf_n\|_\infty\le1\).

For each \(m\), let \(T_{n,m}\) have gamma distribution of shape \(n\) and rate \(m^2\); its normalized mean and variance are \(1/m^2\) and \(1/(nm^4)\). The sign-adjusted derivative is
\[
(-1)^{n-1}\partial_x^{2n-1}f_n(0,z)
=\sum_{m=1}^M\frac1m
\mathbb E(P_{T_{n,m}/n}b_m)(z/\sqrt n).
\]
Here the derivative of \(\sin(mx)\) at zero is \((-1)^{n-1}m^{2n-1}\), which gives the factor \(1/m\). The heat identity implies \(\|P_sb-P_tb\|_\infty\le\|\Delta b\|_\infty |s-t|\), hence
\[
\|\mathbb E P_{T_{n,m}/n}b_m-P_{1/m^2}b_m\|_\infty
\le\|\Delta b_m\|_\infty/(m^2\sqrt n).
\]
With all \(M,D,b_m\) fixed, the derivative at \((0,0)\) after sign adjustment therefore converges to
\[
L_D(g):=\sum_{m=1}^M\frac1m(P_{1/m^2}b_m)(0).
\]
When this value is positive, the defining inequality, \(\|\Delta^n f_n\|_\infty\le1\), and \(A^{1/(2n)}\to1\) give
\[
\liminf_{n\to\infty}C_{D+1}(n,2n-1,\infty)\ge L_D(g).
\tag{1}
\]
For \(L_D(g)\le0\) this lower bound is automatic.

## 2. Arbitrarily large constants

Put \(\delta=1/(10M)\) and \(r_m=\sqrt{2D}/m\). The annuli with radii from \((1-2\delta)r_m\) to \((1+2\delta)r_m\) are pairwise disjoint, since for adjacent \(m,m+1\) the equivalent inequality is \(2\delta(2m+1)<1\). Choose smooth radial cutoffs \(b_m\in[0,1]\) supported in each annulus and equal to one on \((1-\delta)r_m\le |y|\le(1+\delta)r_m\). Their supports are bounded away from zero, so they are smooth with bounded derivatives. At each transverse point at most one cutoff is nonzero, giving \(\|g\|_\infty\le1\).

Let \(Z_m\) have density \(G_{1/m^2}\). Then \(m^2|Z_m|^2/2\) is chi-squared with \(D\) degrees of freedom, with mean \(D\) and variance \(2D\). Chebyshev yields probability at least \(1-2/(D\delta^2)\ge1-\varepsilon\) for \(|m^2|Z_m|^2/(2D)-1|\le\delta\). This implies \(\bigl||Z_m|/r_m-1\bigr|\le\delta\) so \(b_m(Z_m)=1\). Consequently \((P_{1/m^2}b_m)(0)\ge1-\varepsilon\) and (1) proves the harmonic-sum bound. The dimension and cutoffs are fixed before taking \(n\) to infinity.

## 3. Four-dimensional counterexample

The classical sharp theorem of Kolmogorov gives
\[
K(2n,2n-1,L_\infty(\mathbb R))
=\frac{\pi/2}{F_{2n}^{1/(2n)}}<\frac{\pi}{2},\quad
F_j=\frac4\pi\sum_{r=0}^\infty
\frac{(-1)^{r(j+1)}}{(2r+1)^{j+1}}.
\]
Indeed the order-\(2n\) perfect spline has norm \(F_{2n}\), highest derivative of norm one, and \((2n-1)\)-st derivative of norm \(F_1=\pi/2\). For even \(j=2n\ge2\), \(F_j\ge (4/\pi)(1-3^{-(2n+1)})>1\).

Set \(D=3\). For a smooth odd periodic function \(h(s,y)\) with compact transverse support away from \(y=0\), use its sine coefficients \(b_m(y)=(2/\pi)\int_0^\pi h(s,y)\sin(ms)\,ds\) to extend \(L_3\) via an absolutely convergent series. Substitution of the densities in the coefficient formula yields
\[
L_3(h)=\frac{2}{\pi(4\pi)^{3/2}}\int_0^\pi\int_{\mathbb R^3}
h(s,y)\mathcal K(s,y)\,dy\,ds,\quad
\mathcal K(s,y)=\sum_{m\ge1}m^2e^{-m^2|y|^2/4}\sin(ms).
\]
Uniform absolute convergence on the compact transverse support justifies Fubini. For \(s=\pi/2\), \(|y|^2=\log2\), the sum equals
\[
2^{-1/4}\sum_{j\ge0}(-1)^j(2j+1)^2 2^{-j(j+1)}
\le -2^{-1/4}\frac{55}{64}<0.
\]
The alternating terms decrease in absolute value after \(j=1\), since their ratio is at most \((5/3)^2/16<1\); summing \(j=0,1,2\) proves the bound. By continuity at \(y\ne0\), the kernel is negative on a neighborhood inside \(0<s<\pi\), away from \(y=0\). Choose a smooth nonzero nonnegative bump \(h\le1\) supported there and extend it oddly and periodically. It follows that \(L_3(h)<0\).

The square wave \(g_0(s)=\operatorname{sign}(\sin s)\) has sine coefficients \(4/(\pi m)\) at odd \(m\), zero otherwise. In the coefficient formula \(L_3(g_0)=\pi/2\). Thus \(g=g_0-h\) has supremum norm at most one by oddness, and \(L_3(g)>\pi/2\). Fejér means \(g_J\) in the periodic variable are finite odd sine sums preserving the bound \(\|g_J\|_\infty\le1\). Each coefficient is a constant plus a smooth transverse function of compact support. The coefficient series for \(L_3(g)\) is absolutely convergent, by the summability of the square-wave contribution and rapid uniform decay of the smooth bump coefficients. Fejér weights tend to one, so \(L_3(g_J)\to L_3(g)\). Fix \(J\) with strict \(L_3(g_J)>\pi/2\).

Inequality (1) gives \(\liminf_{n\to\infty} C_4(n,2n-1,\infty)>\pi/2\), proving the strict counterexample for every sufficiently large \(n\). Independence of additional coordinates extends this to \(d>4\).

## References and scope

- Z. Ditzian, [Remarks, questions and conjectures on Landau–Kolmogorov-type inequalities](https://doi.org/10.7153/mia-03-02), *Mathematical Inequalities & Applications* 3(1) (2000), 15–24.
- Z. Ditzian, [Multivariate Landau–Kolmogorov-type inequality](https://doi.org/10.1017/S0305004100067839), *Mathematical Proceedings of the Cambridge Philosophical Society* 105(2) (1989), 335–350. Existence for each pair of admissible orders, not order-uniform boundedness.
- A. N. Kolmogorov, *On inequalities between the upper bounds of the successive derivatives of an arbitrary function on an infinite interval*, Uchenye Zapiski Moskovskogo Gosudarstvennogo Universiteta, Matematika 30 (1939), 3–16.
- A. P. Goncharov, [Kolmogorov–Landau functions](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2010/files_CTF-2010/15-Goncharov.pdf), in *Constructive Theory of Functions, Sozopol 2010* (2012), 118–125, sharp one-variable formula on p. 118.
- V. F. Babenko et al., [On some sharp Landau–Kolmogorov–Nagy type inequalities in Sobolev spaces of multivariate functions](https://arxiv.org/abs/2307.06188), *Ukrainian Mathematical Journal* 75 (2024), 1525–1532 (different gradient and seminorm formulation).

Only Conjecture (B) and the associated p. 18 uniform-boundedness assertion are answered. Timofeev's \(n=k=1\) sharp constant, cited by Ditzian, is unchanged. No claim is made about Conjectures (A),(C) or about other local-supremum problems.

## AI Usage

OpenAI Dot located and checked the original question, developed the Gaussian transfer and both counterexamples, and prepared this exposition.

## AI Reviewers

A different OpenAI Dot researcher independently checked the exact original statement, Gaussian limit, one-dimensional sharp benchmark, both counterexamples and their scope, and related work. No formal verification or independent human review is claimed.

