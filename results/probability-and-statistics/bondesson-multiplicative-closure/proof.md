# Original questions

Bondesson (Bondesson 2015) proved that generalized gamma convolutions on the positive half-line are closed under independent multiplication. His Theorem 2 extends this to symmetric extended generalized gamma convolutions (EGGCs) on $\mathbb R$. For all EGGCs, and for two other classes on the positive half-line, he asked whether product closure holds:

> “is there a version of it valid for all EGGCs?” *[Bondesson, Section 9(i), p. 1079 (online 2013, journal 2015)](https://doi.org/10.1007/s10959-013-0523-y)*

Section 9(iv) asks the same for the Goldie–Steutel–Bondesson class (GCMED or BO), and Section 9(v) for positive self-decomposable laws. We answer these three closure questions in the negative.

We use the standard Lévy-density characterizations (Bondesson 1992; Sato 1999; Schilling, Song, and Vondraček 2012). On the positive half-line, the BO condition is that the Lévy density $l(z)$ is completely monotone; self-decomposability requires its radial function $k(z)=zl(z)$ to be nonincreasing. An EGGC on $\mathbb R$ has completely monotone radial functions on both sides of zero. Translation does not change the Lévy measure.

# Extended gamma convolutions

Let $X,Y$ be independent normals of nonzero variances $\sigma_X^2,\sigma_Y^2$, with standardized means $a,b$. The orthogonal sum and difference of their standardized variables are independent unit-variance normals $U,V$, with means $m_+=(a+b)/\sqrt2$ and $m_-=(a-b)/\sqrt2$. Then $$\frac{XY}{\sigma_X\sigma_Y}=\frac{U^2-V^2}{2}.$$ For $G\sim\mathcal N(m,1)$, Gaussian integration gives the Laplace exponent of $G^2/2$: $$-\log\mathbb E e^{-sG^2/2}
 =\tfrac12\log(1+s)+\tfrac{m^2}{2}\frac{s}{1+s}.$$ Its Lévy density is $e^{-z}(1/(2z)+m^2/2)$. The positive and negative radial functions of the difference are thus $e^{-z}(1/2+(m_\pm^2/2)z)$, respectively. For $c>0$, the $n$-th signed derivative of $e^{-z}(1/2+cz)$ equals $e^{-z}(1/2+cz-nc)$, which is negative at $z=1$ for large $n$. Therefore the product is an EGGC exactly when both normals are centered. In particular two independent $\mathcal N(1,1)$ variables refute (i). The normal-product representation is known in greater generality (Gaunt 2026); we use its consequence for the Thorin class, not a new representation. This refutation does not address whether a positive GGC multiplier can preserve every real EGGC.

# The Bondesson class

Let $J_\varepsilon,J'_\varepsilon$ be independent compound Poisson variables of rate $\varepsilon$ with unit exponential jumps, and use the two BO variables $1+J_\varepsilon$ and $1+J'_\varepsilon$. Set $Z=(1+J_\varepsilon)(1+J'_\varepsilon)-1$, with law $\mu_\varepsilon$ and atom $e^{-2\varepsilon}$ at zero. If $Z$ is infinitely divisible, this atom forces zero drift and a finite Lévy measure of mass $2\varepsilon$, by letting the Laplace parameter increase to infinity.

Write $\nu(dz)=e^{-z}\,dz$ on $z>0$, and $\nu_+$ for the pushforward of $\nu\otimes\nu$ by $x+y+xy$. Separating the possibilities with zero, one, or two jumps gives, in total variation as $\varepsilon\downarrow0$, $$e^{2\varepsilon}\mu_\varepsilon
 =\delta_0+2\varepsilon\nu+
   \varepsilon^2(\nu*\nu+\nu_+)+O(\varepsilon^3).$$ The two jumps in one factor give the convolution term; one jump in each gives $\nu_+$. For small $\varepsilon$ the convolution-logarithm series of this atom-normalized measure converges in total variation, since its distance from $\delta_0$ is $e^{2\varepsilon}-1<1$. If the product is infinitely divisible, this logarithm must be its Lévy measure by Laplace uniqueness. Expanding it gives the signed measure $$\Lambda_\varepsilon
 =2\varepsilon\nu+\varepsilon^2(\nu_+-\nu*\nu)+O(\varepsilon^3).$$

The second-order density $L$ satisfies, by changing $y=(z-x)/(1+x)$, $$g(z):=e^zL(z)=
 \int_0^z \frac{\exp(x(z-x)/(1+x))}{1+x}\,dx-z .$$ It is smooth from the right at zero, with $g''(0)=-1$: the derivative of the first boundary contribution $1/(1+z)$ is $-1$, and the other terms vanish at zero. Thus $(D+1)^2L=e^{-z}g''(z)<0$ on a small positive interval, where $D$ denotes differentiation. But any completely monotone density $l$ satisfies $(D+1)^2l\ge0$, by applying the operator to its mixture of exponentials. Take a nonzero nonnegative smooth test $F$ compactly supported in that interval. For a BO product, integration by parts gives $\int(F''-2F'+F)\,d\Lambda_\varepsilon\ge0$. The first-order contribution vanishes since $(D+1)^2e^{-z}=0$. The second-order contribution is strictly negative and the total variation remainder is $O(\varepsilon^3)$. This contradicts BO membership for all sufficiently small $\varepsilon>0$, answering (iv).

# Positive self-decomposable laws

Keep the same product construction, now taking $J_\varepsilon$ to be the time-$\varepsilon$ increment of the driftless subordinator with Lévy measure $\nu(dx)=\mathbf1_{\{0<x\le1\}}\,dx/x$. The radial function of $J_\varepsilon$ is $\varepsilon\mathbf1_{\{0<x\le1\}}$, so the shifted variables are positive and self-decomposable. Write $z_+=x+y+xy,\ z_0=x+y$, and put $\psi_\varepsilon(s)=-\log\mathbb E e^{-sZ}$. For each fixed $s>0$, $$\label{eq:expansion}
 \begin{split}
 \psi_\varepsilon'(s)&=
 2\varepsilon\int_0^1e^{-sx}\,dx\\[-2pt]
 &\quad+\varepsilon^2
  \int_0^1\!\!\int_0^1
  \bigl(z_+e^{-s z_+}-z_0e^{-s z_0}\bigr)\frac{dx\,dy}{xy}
  +o(\varepsilon^2).
 \end{split}$$

To justify the expansion, compare $h_s(x,y)=e^{-s z_+}-e^{-s z_0}$. Both $h_s$ and $\partial_s h_s$ vanish on the axes and their mixed $x,y$ derivatives are bounded on the nonnegative quadrant. For either such function $h$ one has $$\mathbb E h(J_\varepsilon,J'_\varepsilon)
  =\varepsilon^2\iint h(x,y)\,\nu(dx)\nu(dy)
         +o(\varepsilon^2).$$ Indeed, with jumps truncated below $\delta>0$, write the left side as the double time integral of the two independent semigroups applied to the double generator, evaluated at $(0,0)$. This follows by applying $P^x_\varepsilon-I$ and $P^y_\varepsilon-I$, since $h$ vanishes on the axes. The double generator integrates $\Delta_x\Delta_y h$ against $\nu(dx)\nu(dy)$ at each basepoint. The bounded mixed derivative gives $|\Delta_x\Delta_y h|\le Cxy$. Hence the generator is bounded and continuous, and truncation changes it uniformly by $O(\delta)$; the omitted jumps also tend to zero in mean. Letting $\delta\downarrow0$ in the double integral and then $\varepsilon\downarrow0$ by stochastic continuity proves the expansion. Applying it to both functions gives the difference of the product and sum Laplace transforms and their derivatives. The sum has exact exponent $2\varepsilon\int_0^1(1-e^{-sx})\,dx/x$. Taking the logarithm and differentiating now proves (1).

If $Z$ were self-decomposable then $\psi_\varepsilon'(s)=d+\int_0^\infty e^{-sz}k_\varepsilon(z)\,dz$, with $k_\varepsilon$ nonnegative and nonincreasing. For a nonnegative finite exponential sum $F(z)=\sum_i a_i e^{-s_i z}$, $s_i>0$, satisfying $F(0)=F'(0)=0$, this implies $$I_\varepsilon:=\sum_i(-s_i a_i)\psi_\varepsilon'(s_i)
   =\int_0^\infty F'(z)k_\varepsilon(z)\,dz
   =\int_0^\infty F(z)(-dk_\varepsilon(z))\ge0 .$$ The drift cancels and the boundary at zero vanishes because $F=O(z^2)$ and $k_\varepsilon$ is decreasing and integrable near zero. If $F(1)=0$ as well, the linear term in (1) vanishes and the quadratic coefficient is $$I_2(F)=\int_0^1\!\!\int_0^1
   \bigl[z_+F'(z_+)-z_0F'(z_0)\bigr]\frac{dx\,dy}{xy}.$$ This functional is continuous in the $C^2([0,3])$ norm: the bracket is bounded by $$xy\sup_{[0,3]}|F'+zF''|.$$

For a nonzero nonnegative smooth bump $F_0$ supported in $(1,2)$, change variables to $z$ in the two terms. Their $x$-ranges at $z$ are $[(z-1)/2,1]$ and $[z-1,1]$, respectively. The radial integrand in both is $z/[x(z-x)]$. Their difference integrates to $$\int_{(z-1)/2}^{z-1}\frac{z}{x(z-x)}\,dx=\log(1+z).$$ Consequently $I_2(F_0)=-\int_1^2 F_0(z)/(1+z)\,dz<0$.

To impose the exact zeros with finitely many Laplace evaluations, set $H(z)=e^{-z}(1-e^{-z})^2(e^{-z}-e^{-1})^2$. Use $F_0(z)=H(z)q(e^{-z})^2$ for a nonzero smooth $q$ supported in $(e^{-2},e^{-1})$. Approximate $q$ in $C^2([e^{-3},1])$ by a real polynomial $p$; this follows by uniformly approximating its second derivative and integrating twice. Then $F(z)=H(z)p(e^{-z})^2$ is a nonnegative finite exponential sum with the three required zeros, and for a sufficiently close approximation $I_2(F)<0$. Fix that sum. Equation (1) at its finitely many $s_i$ gives $I_\varepsilon=\varepsilon^2I_2(F)+o(\varepsilon^2)<0$ for all sufficiently small $\varepsilon>0$. This contradicts self-decomposability and answers (v).

# Related Work

Bondesson’s positive GGC and symmetric EGGC results are unchanged (Bondesson 2015). Kloster (Kloster 2026, Corollary 1.1) proves that a strictly positive multiplier with hyperbolically completely monotone density preserves every real EGGC. That positive theorem is compatible with the real-normal counterexample. Gaunt (Gaunt 2026) gives the noncentral chi-square difference representation and self-decomposability of normal products. The positive counterexamples above neither use the normal example nor assert that the products are not infinitely divisible.

# AI Usage

OpenAI Dot identified the three distinct Lévy obstructions, derived the two small-intensity product expansions, and built the finite exponential test for the Dickman example.

# AI Reviewers

An independent OpenAI research agent checked the convolution logarithm, both second-order Lévy tests, the mixed-generator cutoff argument, and the precise scope of the Gaussian counterexample.





Bondesson, Lennart. 1992. *Generalized Gamma Convolutions and Related Classes of Distributions and Densities*. Vol. 76. Lecture Notes in Statistics. Springer.





———. 2015. “A Class of Probability Distributions That Is Closed with Respect to Addition as Well as Multiplication of Independent Random Variables.” *Journal of Theoretical Probability* 28: 1063–81. <https://doi.org/10.1007/s10959-013-0523-y>.





Gaunt, Robert E. 2026. “On the Product of Correlated Normal Random Variables and the Noncentral Chi-Square Difference Distribution.” *Statistics & Probability Letters* 227: 110554. <https://doi.org/10.1016/j.spl.2025.110554>.





Kloster, Thomas K. 2026. “A Characterization and Closure Property of Thorin’s Class.” <https://arxiv.org/abs/2611.01058>.





Sato, Ken-iti. 1999. *Lévy Processes and Infinitely Divisible Distributions*. Cambridge University Press.





Schilling, René L., Renming Song, and Zoran Vondraček. 2012. *Bernstein Functions: Theory and Applications*. 2nd ed. De Gruyter.




