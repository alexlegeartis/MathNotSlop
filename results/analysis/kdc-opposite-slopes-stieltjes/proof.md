# Question and notation

After proving bounds for convex integrands, Kikianty, Dragomir and Cerone imposed opposite endpoint slopes and asked (Kikianty, Dragomir, and Cerone 2009, Open Problem 2):

> *Are the inequalities in Corollaries 1 and 2 sharp?*

Kikianty repeated the question in her thesis (Kikianty 2010, Open Problem 5.3.5). Their Open Problem 1 about three norm-power coefficients is distinct and is not addressed here.

Write $\ell=b-a$, $m=(a+b)/2$, and let $\nu$ be the Stieltjes measure of a nondecreasing integrator $u$, of mass $M=u(b)-u(a)>0$. Equivalently $\nu$ represents $f\mapsto\int_a^b f\,du$ on continuous functions; jumps at endpoints are allowed. For differentiable convex $f$ with $f'(a)=-s$, $f'(b)=s$, $s>0$, set $$D(f)=\int f\,d\nu-\frac M\ell\int_a^b f(v)\,dv,\qquad
 h(t)=\frac{(t-a)^2+(b-t)^2}{2\ell}.$$ The two bounds in the question are $$L:=-s\int h\,d\nu\ \leq\ D(f)\ \leq\
 U(f):=\int(t-m)f'(t)\,d\nu(t).$$ Indeed $h(t)$ is the uniform average of $|t-v|$, and integration by parts gives the original formulas (the second corollary rewrites $U$ under a second-derivative hypothesis). The upper bound follows by averaging the tangent inequality at $t$; the lower by averaging $f(v)\le f(t)+s|v-t|$. The affine tests from the unconstrained theorem do not give sharpness under the opposite-slopes condition.

# A fixed integrator



**Theorem 1**. *The closure of the range of $D(f)$ is the range, for $a\le z\le b$, of $$H(z)=s\left[\int|t-z|\,d\nu(t)-M h(z)\right].$$ The sharp upper-bound surplus is $$\inf_f[U(f)-D(f)]=\frac{s}{\ell}
 \inf_{\substack{a<z<b\\ \nu\{z\}=0}}
 \left[(z-a)^2\nu((z,b])+(b-z)^2\nu([a,z))\right].$$ Both conclusions hold unchanged if only $C^\infty$ integrands are allowed.*





*Proof.* The distributional curvature of $f$ has mass $2s$ and no atoms, since the nondecreasing derivative of a differentiable convex function is continuous, with its one-sided endpoint limits fixed. Consequently $$f(t)=C+s\int_{(a,b)}|t-z|\,\eta(dz)$$ for a nonatomic probability $\eta$. Conversely every smooth probability density compactly supported in $(a,b)$ gives an admissible smooth $f$. As $D$ kills constants, $D(f)=\int H\,d\eta$. The continuous function $H$ attains its minimum and maximum; smooth bumps approximate any point mass, including from the interior at an endpoint. This proves the first assertion.

For $q_z(t)=(t-z)_+$ and $\nu\{z\}=0$, direct integration gives $$U(q_z)-D(q_z)=(z-m)\nu((z,b])+\frac{M(b-z)^2}{2\ell}.$$ The affine term in $|t-z|=2q_z(t)-(t-z)$ has zero upper surplus. The countable set of $\nu$-atoms has zero $\eta$-measure. Integrating the displayed identity thus gives the upper formula as a lower bound for the surplus. At a nonatom $z$ its integrand is continuous, so concentrating a smooth density there realizes the limiting value. ◻



# Quantitative sharpness and the historical answer

Put $P=\nu/M$. Since, for $t\ge z$, $$|t-z|+h(t)-h(z)=(t-z)(t+z-2a)/\ell\ge (t-z)^2/\ell$$ (and for $t\le z$ the numerator is $(z-t)(2b-t-z)$), the theorem gives $$D(f)-L\ge \frac{sM}{\ell}\operatorname{Var}_{P}(t).$$ Thus $L$ is sharp for a fixed $\nu$ exactly when $\nu$ is a point mass: if $\nu=M\delta_z$, approximate the hinge at $z$. The variance coefficient cannot be increased: for $P=(1-\varepsilon)\delta_a+\varepsilon\delta_b$, approach a hinge at $a$. The limiting surplus is $sM\varepsilon\ell$ and the correction is $sM\varepsilon(1-\varepsilon)\ell$.

Write $\alpha=\nu\{a\}$, $\beta=\nu\{b\}$. Retaining only the endpoints and minimizing the resulting quadratic in $z$ yields $$U(f)-D(f)\ge s\ell\frac{\alpha\beta}{\alpha+\beta},$$ interpreted as zero when both masses vanish. This correction, as a function of endpoint masses alone, cannot be improved: use $\nu=\alpha\delta_a+\beta\delta_b$ when their sum is positive. When an endpoint has zero mass the corresponding one-sided limit in the theorem is zero, even in the presence of interior mass. Thus the original upper bound is sharp for a fixed $\nu$ precisely when one endpoint has no mass.

In particular *both* original bounds are sharp universally, also for the twice differentiable class. To witness nonzero limiting values, take $\nu=\delta_t$ with $m<t<b$. Approaching a hinge at $t$ gives $D(f)\to L<0$. Approaching a hinge at $a$ instead gives $D(f),U(f)\to s(t-m)>0$ with $f'(a)=-s$ throughout. These examples may also be smoothed in the integrator by a diagonal limit.

# Related Work

The inequalities and the unconstrained sharpness comparison are due to (Kikianty, Dragomir, and Cerone 2009). The integral representation by the derivative’s Stieltjes measure is classical. Our contribution is the constrained sharpness and the exact fixed-integrator envelopes, not a new unconstrained Grüss inequality.

# AI Usage

OpenAI Dot developed the hinge extremization, the fixed-integrator sharpness criteria, and the variance and endpoint corrections.

# AI Reviewers

A separate OpenAI Dot agent checked the curvature representation, both extremal envelopes, and the limiting cases at endpoint atoms. No human or proof-assistant verification is claimed.





Kikianty, Eder. 2010. “Hermite–Hadamard Inequality in the Geometry of Banach Spaces.” PhD thesis, Victoria University.





Kikianty, Eder, Sever S. Dragomir, and Pietro Cerone. 2009. “Inequalities of Grüss Type Involving the $p$-HH-Norms in the Cartesian Product Space.” Research Group in Mathematical Inequalities; Applications.




