# The exponential-time rate and generalized gamma convolutions (2012)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Membership in the class of generalized gamma convolutions can depend on the rate of an independent exponential time, even for a fixed inverse Gaussian subordinator. More generally, if a tempered stable subordinator has Laplace exponent $d((u+b)^\alpha-b^\alpha)$ with $0<\alpha<1$, then its value at an independent gamma time of any positive shape and rate $q$ is a generalized gamma convolution exactly when $q\ge db^\alpha$. The negative regime follows from a pole whose residue exceeds the entire possible mass of the Thorin measure. This resolves the 2012 question of Behme, Maejima, Matsui and Sakuma.

## Original question

[Behme, Maejima, Matsui and Sakuma (2012), Remark 3.10, arXiv p. 8](https://arxiv.org/pdf/1211.5281v1#page=8) ask whether the rate of an independent exponential time can affect the generalized gamma convolution property of a fixed Lévy process evaluated at that time. Their preceding Example 3.9 establishes the positive inverse Gaussian regime. We prove that their threshold is necessary as well as sufficient. This is one original question.

## Result

Let $0<\alpha<1$, $b>0$, $d>0$. Let $\eta=(\eta_t)_{t\ge0}$ be the tempered stable subordinator specified by


$$
\mathbb E e^{-u\eta_t}=\exp(-t\phi(u)),\qquad
\phi(u)=d((u+b)^\alpha-b^\alpha)\quad (u\ge0).
$$


Here a subordinator is a nondecreasing Lévy process, starting at zero. Let $G_{m,q}$ be independent of $\eta$ and gamma distributed with shape $m>0$ and rate $q>0$, meaning Laplace transform $(q/(q+u))^m$. The exponential variable in the original problem corresponds to $m=1$. Then


$$
\mathcal L(\eta_{G_{m,q}})\ \text{is a generalized gamma convolution (GGC)}
\qquad\Longleftrightarrow\qquad
q\ge d b^\alpha.
$$


At equality the resulting law is gamma with shape $\alpha m$ and rate $b$. In the strictly supercritical regime an explicit positive Thorin measure is given below. For $0<q<db^\alpha$, the logarithmic derivative of the Laplace transform cannot be a Stieltjes function; thus the law is not a GGC. In particular with the inverse Gaussian source parameters $\beta,\delta>0$, take $\alpha=1/2$, $b=\beta^2/2$, $d=\delta\sqrt2$, and $m=1$. The GGC property holds exactly for the exponential rate $q=\lambda\ge\delta\beta$. Fixing $\beta=\delta=1$, the rates $\lambda=1$ and $\lambda=1/2$ give opposite outcomes for the same subordinator. This refutes the source's universal no-influence conjecture. The gamma-time extension and general tempered stable family are companions of one original conjecture, not separate posed questions or counts.

## Proof

The specified $\phi$ is a subordinator Laplace exponent because


$$
\phi(u)=\frac{d\alpha}{\Gamma(1-\alpha)}
\int_0^\infty(1-e^{-ux})e^{-bx}x^{-1-\alpha}\,dx .
$$


This follows by differentiating in $u$, using the gamma integral, and checking value zero at $u=0$. The measure in the integral is a Lévy measure since $\alpha<1$ and $b>0$. In particular $\mathbb E\eta_1=d\alpha b^{\alpha-1}<\infty$, so the source's finite log-moment context is satisfied.

Conditioning on the independent gamma time gives the Laplace transform


$$
L(u)=\left(\frac{q}{q+d((u+b)^\alpha-b^\alpha)}\right)^m.
$$


Put $c=q/d-b^\alpha$, which can have either sign but satisfies $c>-b^\alpha$, and define $F(u)=-\frac{d}{du}\log L(u)$. Then


$$
F(u)=\frac{m\alpha (u+b)^{\alpha-1}}{(u+b)^\alpha+c},\qquad u>0. \tag{1}
$$


The standard Thorin representation (already given in the original paper's (2.1), arXiv p.4; Bondesson, *Generalized Gamma Convolutions and Related Classes of Distributions and Densities*, 1992, and the classical Stieltjes representation) characterizes GGC probability laws by


$$
L(u)=\exp\left(-a_0u-\int_{(0,\infty)}\log(1+u/x)\,\nu(dx)\right), \tag{2}
$$


with $a_0\ge0$, $\nu$ a positive measure, and the integral finite for positive $u$. In particular differentiating (2) gives


$$
F(u)=a_0+\int_{(0,\infty)}\frac{\nu(dx)}{u+x}. \tag{3}
$$


Differentiation is legitimate on compact positive real intervals; the integrability of $\log(1+u/x)$ also bounds $1/(u+x)$ there. Conversely, if (3) holds and the integral of (3) from 0 to any positive $u$ is finite, then integration and $L(0)=1$ recover (2), by Tonelli for the nonnegative integrand. This is the Stieltjes derivative criterion. Any function (3) has nonpositive imaginary part in the open upper complex half-plane, where its analytic continuation is obtained by the same integral. For clarity, finiteness of the integral at positive $u$ implies local uniform convergence on compact subsets of the slit plane $\mathbb C\setminus(-\infty,0]$, using a bound $C_K/(1+x)$ on $1/|z+x|$. This extends the value on the positive reals uniquely and justifies the analytic comparison.

**Necessity for negative $c$: branch sign.** For complex $z$ in the upper half-plane use the principal powers of $w=z+b$. The resulting right side of (1) is analytic there: $w^\alpha$ has strictly positive imaginary part, so the denominator cannot vanish. It agrees with the analytic function near positive $u$. Suppose $c<0$. At the boundary point $z=-b-r+i0$ for any $r>0$,


$$
w^\alpha=r^\alpha e^{i\pi\alpha},\qquad
w^{\alpha-1}=-r^{\alpha-1}e^{i\pi\alpha}.
$$


Substitution into (1) gives


$$
\operatorname{Im}F(-b-r+i0)=
-\frac{m\alpha\,c\,r^{\alpha-1}\sin(\pi\alpha)}
{r^{2\alpha}+2c r^\alpha\cos(\pi\alpha)+c^2}.
\tag{4}
$$


The denominator is the squared modulus of $c+r^\alpha e^{i\pi\alpha}$, strictly positive, and $\sin(\pi\alpha)>0$. Thus (4) is strictly positive when $c<0$. By continuity of the boundary limit the imaginary part is also positive at nearby points in the upper half-plane, contradicting (3). So the law cannot be GGC.

An even shorter equivalent necessity uses the finite total Thorin measure: by (1), $uF(u)\to m\alpha$ as $u\to+\infty$. Under (3), monotone convergence forces $a_0=0$ and $\nu((0,\infty))=m\alpha$. For $c<0$, put $x_*=b-(-c)^{1/\alpha}$, which belongs to $(0,b)$ because $q>0$. The right side of (1) has a simple pole at $z=-x_*$, of residue $m$: the derivative of $(z+b)^\alpha+c$ is $\alpha(z+b)^{\alpha-1}$, nonzero at that point. With (3), taking $z=-x_*+i\varepsilon$ gives $i\varepsilon F(z)\to\nu(\{x_*\})$ by dominated convergence (the integrand $i\varepsilon/(x-x_*+i\varepsilon)$ is bounded by 1, and $\nu$ finite). Thus this one atom would have mass $m>m\alpha$, contradicting the whole measure's mass. Either argument is sufficient; the latter also shows why the parameter threshold is structural.

**Sufficiency for $c=0$.** At equality $q=db^\alpha$,


$$
L(u)=(b/(b+u))^{\alpha m},
$$


the transform of a gamma law of shape $\alpha m$ and rate $b$. Its Thorin measure is the point mass $\alpha m\,\delta_b$. For the source's inverse Gaussian case this direction is already established in Example 3.9 (and equality already in Behme's 2011 dissertation).

**Sufficiency for $c>0$; explicit measure.** The function


$$
H(w)=\frac{m\alpha w^{\alpha-1}}{w^\alpha+c}
$$


on the slit plane $\mathbb C\setminus(-\infty,0]$ has no poles there, since $w^\alpha$ has argument strictly between $-\pi\alpha$ and $\pi\alpha$ and cannot equal $-c$. On large circles it is $O(|w|^{-1})$; on small circles centered at zero it is $O(|w|^{\alpha-1})$. The Cauchy formula applied to $H(\zeta)/(\zeta-w)$ along a large circle with a cut along the negative real ray and a small circle excising zero gives, for positive $w$,


$$
H(w)=\int_0^\infty \frac{-\pi^{-1}\operatorname{Im}H(-r+i0)}{w+r}\,dr. \tag{5}
$$


To see the limiting contour explicitly, the large-circle integral tends to zero by the $O(R^{-1})$ bound, the small-circle integral by $O(\varepsilon^\alpha)$; the lower bank is the conjugate of the upper bank. Their orientations give the negative upper imaginary part. The integrals converge at both ends, because the density from (4) is $O(r^{\alpha-1})$ at zero and $O(r^{-\alpha-1})$ at infinity and has no singularity at finite positive $r$. Using (4) with positive $c$ in (5), and shifting $w=u+b$, proves (3) with $a_0=0$ and the explicitly positive Thorin measure


$$
\nu(dx)=
\frac{m\alpha c\sin(\pi\alpha)}{\pi}
\frac{(x-b)^{\alpha-1}\mathbf 1_{\{x>b\}}\,dx}
{(x-b)^{2\alpha}+2c(x-b)^\alpha\cos(\pi\alpha)+c^2}.
\tag{6}
$$


This measure is finite by the endpoint bounds and supported on $[b,\infty)$, so (2) is finite at every positive $u$; integration of (3) from zero proves the GGC property. The positive $c$ formula is the known positive Mittag-Leffler/Lamperti Thorin density shifted and scaled (see related work below); it is derived here for completeness, not asserted novel.

Combining the three cases proves the asserted equivalence. In the source inverse Gaussian case, $\phi(u)=\delta(\sqrt{\beta^2+2u}-\beta)$ corresponds precisely to $\alpha=1/2,\ b=\beta^2/2,\ d=\sqrt2\,\delta$, hence $db^\alpha=\delta\beta$. For instance, fixing $\delta=\beta=1$, $\eta_{\tau_1}$ is gamma $(1/2,1/2)$ in shape/rate notation, whereas $\eta_{\tau_{1/2}}$ is not GGC. In the latter case one can see the contradiction directly from $F(z)=1/[\sqrt{1+2z}(\sqrt{1+2z}-1/2)]$; at $z=-1+i0$, its value is $1/(-1-i/2)=(-4+2i)/5$, with positive imaginary part.


## Relation to previous work

The positive inverse Gaussian regime is known from the original Example 3.9, with its boundary already in [Behme (2011), Example 4.12](https://www.uni-ulm.de/fileadmin/website_uni_ulm/mawi.inst.050/people/lindner/behme_thesis.pdf#page=77). The Thorin representation and the Stieltjes sign/mass criteria are classical. The tempered positive Linnik family, its gamma boundary and its self-decomposability properties have been studied by [Barabesi et al. (2016)](https://doi.org/10.1214/16-EJS1214) and [Torricelli et al. (2022), Section 2](https://arxiv.org/abs/2105.00988v2). The positive-parameter Thorin density is already given in [Torricelli (2026), equations (4.14)–(4.16)](https://arxiv.org/pdf/2503.09574v1#page=18). The associated tempered geometric family appears in [Torricelli (2025)](https://doi.org/10.1017/apr.2025.12).

[Kumar et al. (2019)](https://doi.org/10.1080/03610926.2017.1410719) study gamma-subordinated tempered stable processes; full article inaccessible. [Gajda's 10 April 2023 retrospective, pp. 8–10 (PDF 11–13)](https://wmat.pwr.edu.pl/d/uGBUKOTtQKxVvBEJ0ShNuClBQSXl0WEFABWdbExYbWGFBRAg9RgNtcXccVjU3ClVBDkNFeXtfXVQU/h_gajda_autoreferat.pdf#page=11) reproduces the density results as Theorems 3.1–3.2 for the strictly positive shifted parameter. The present contribution is the obstruction for the negative parameter, giving the exact threshold and counterexample. No claim is made to a new representation of GGCs or to a classification of all Lévy processes.

## AI Usage

OpenAI Dot identified the source question, derived the rate threshold and prepared this note.

## AI Reviewers

A separate OpenAI Dot mathematical research agent independently checked the original formulation, the mathematical proof and the scoped priority evidence.
