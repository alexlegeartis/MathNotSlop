# Original questions

On slide 11 of his ETH Zürich talk of 15 October 2015 (Stoyanov 2015), Stoyanov considered $X=E^3$ for a standard exponential $E$. Set $\alpha=1/3$ and, for $x>0$, write $$f(x)=\alpha x^{\alpha-1}e^{-x^\alpha},
 \qquad h(x)=\sin(\sqrt3 x^\alpha-\pi/3),
 \qquad f_\epsilon=f(1+\epsilon h),\quad |\epsilon|\le1.$$ He conjectured that nonzero perturbations have infinitely many modes and are not infinitely divisible. He also asked whether the moments $(3k)!$ determine the law among absolutely continuous unimodal laws, among infinitely divisible ones, or when both conditions are imposed.



**Theorem 1**. *The densities $f_\epsilon$ all have moments $(3k)!$, $k=0,1,\ldots$. They are strictly decreasing on $(0,\infty)$ for $|\epsilon|\le1/2$ and have infinitely many local maxima for $1/2<|\epsilon|\le1$. For some $\epsilon_0>0$, they are additively infinitely divisible for every $|\epsilon|<\epsilon_0$.*



# Moments and modality

Under $t=x^\alpha$ the measure $f(x)\,dx$ is $e^{-t}dt$. The perturbation does not change any moment, since $$\operatorname{Im}\{e^{-i\pi/3}\Gamma(3k+1)
                          (1-i\sqrt3)^{-3k-1}\}=0 .$$ For $|\epsilon|<1$, logarithmically differentiating $f_\epsilon(t^3)$ as a function of $t$ gives $$-1-\frac2t+
 \frac{\epsilon\sqrt3\cos(\sqrt3t-\pi/3)}
      {1+\epsilon\sin(\sqrt3t-\pi/3)}.$$ The maximum over a period of its last term is $\sqrt3|\epsilon|/\sqrt{1-\epsilon^2}$, by maximizing the square with respect to the sine of the phase. That maximum is at most one exactly when $|\epsilon|\le1/2$, so in this range the derivative is strictly negative. Above the threshold the derivative is positive and negative at successive phases in each sufficiently late period, giving infinitely many local maxima. At $|\epsilon|=1$ the same conclusion follows from the intervals between consecutive zeros of the density.

# A convolution norm for the Weibull tail

We use convolution on $[0,\infty)$ with unit $\delta_0$. Put $w(x)=x^{\alpha-1}e^{-x^\alpha}$. Let $\mathcal A$ consist of $c\delta_0+u(x)\,dx$ with finite norm $|c|+\|u\|_w$, where $\|u\|_w$ is the essential supremum of $|u|/w$. Also write $\mathcal B$ for the unitized $L^1(0,\infty)$ convolution algebra. The key point is that if $\|u\|_1<1$ and $\|u\|_w<\infty$, then $\delta_0+u\,dx$ is invertible in $\mathcal A$.

Indeed, with $\kappa=2^\alpha-1<1/2$, for $0<y\le x/2$, $$\frac{w(x-y)}{w(x)}\le 2^{1-\alpha}e^{\kappa y^\alpha}.$$ This follows because $t^\alpha-(t-1)^\alpha$ is decreasing for $t\ge2$. Split a density convolution at $x/2$, bound the factor at $x-y$ using this ratio, and use Cauchy–Schwarz in the other variable: $$\int_0^\infty |u(y)|e^{\kappa y^\alpha}\,dy
 \le C\|u\|_1^{1/2}\|u\|_w^{1/2}.$$ Here $\int w(y)e^{2\kappa y^\alpha}\,dy<\infty$. This proves bounded multiplication; after rescaling the norm by a constant we have a Banach algebra. Including the atom and the atom-density cross term gives $$\|A^{*2}\|_{\mathcal A}
       \le C\|A\|_{\mathcal A}^{3/2}\|A\|_{\mathcal B}^{1/2}.$$ Apply this inequality to $A^{*n}$ and take $n$th roots. By the spectral radius formula the spectral radii agree in the two algebras (the easier inequality is by the continuous inclusion). Thus if $\|u\|_1<1$, the convolution powers of $u$ have spectral radius less than one also in $\mathcal A$. The Neumann series proves the stated inversion.

# The fractional derivative and its inverse

Write $\mathcal L$ for the Laplace transform, fix $b=1/300$, and put $$p(x)=\frac{e^{-bx}x^{-\alpha}}{\Gamma(1-\alpha)},\qquad
 f_d(x)=\alpha x^{\alpha-1}e^{-d x^\alpha},
 \quad d\in\{1,1+i\sqrt3,1-i\sqrt3\}.$$ Thus $f=f_1$ and $\eta=fh$ is a linear combination of the complex kernels $f_d$. For $u_d=p*f_d$, the scaled beta integral is $$u_d(x)=\frac{\alpha}{\Gamma(1-\alpha)}
 \int_0^1 v^{-\alpha}(1-v)^{\alpha-1}
         e^{-bxv-d x^\alpha(1-v)^\alpha}\,dv.$$ It gives $u_d(0+)=c:=\alpha\Gamma(\alpha)>0$ and $u_d'(x)=O(x^{\alpha-1})$ near zero, by differentiating under the integral against the integrable beta weight. At infinity $u_d$ and $u_d'$ are $O(w(x))$. To see this, split the convolution at $x/2$. In the part where the argument $y$ of $p$ is at most $x/2$, bound $f_d(x-y)$ and its derivative by $Cw(x-y)\le Cw(x)e^{\kappa y^\alpha}$ and integrate against $p(y)$. In the other part integrate $f_d(y)$ against $p(x-y)$ or its derivative for $y\le x/2$, both exponentially small in $x$. The moving endpoint terms cancel. It follows that $q_d=u_d'+bu_d$ has finite $\|\cdot\|_w$ norm. Integration by parts gives $$\mathcal L(c\delta_0+q_d\,dx)(s)=(s+b)^\alpha\,\mathcal L f_d(s).$$ In particular we have elements $A_f,A_\eta$ of $\mathcal A$ whose transforms are obtained by applying the same multiplier to $f,\eta$.

For the baseline $u=u_1$, $q=q_1$, the scaled integral for $q=u'+bu$ has multiplier $b(1-v)-\alpha x^{\alpha-1}(1-v)^\alpha$. Thus $q(x)\le0$ for $x\le(\alpha/b)^{1/(1-\alpha)}=1000$, and $q_+$ is everywhere at most $bu$. The probability density $b^{1-\alpha}u$ is that of an independent sum of $E^3$ and a gamma variable with shape $1-\alpha$ and rate $b$. Its mean is $6+(1-\alpha)/b=206$, so $$\int q_+ \le b^\alpha(206/1000),
 \qquad \int q=b^\alpha-c .$$ Consequently $\|q\|_1=-\int q+2\int q_+<c$. The preceding inversion criterion proves that $A_f=c\delta_0+q\,dx$ is invertible in $\mathcal A$. Thus $R=A_\eta*A_f^{-1}$ is real in $\mathcal A$, has Laplace transform $\mathcal L\eta/\mathcal L f$, and has mass zero.

# Infinite divisibility survives

The baseline Weibull law is a generalized gamma convolution, by the classical result of Bondesson (Bondesson 1979, Theorem 1) applied to the normalized densities $x^{\alpha-1}(1+x^\alpha/n)^{-n}$ and then passing to a weak limit. It is self-decomposable and has Lévy density $\ell(x)=k(x)/x$ with $k$ decreasing. We claim that $\ell(x)\ge c_0w(x)$ for some $c_0>0$.

The ratio estimate from the convolution section, splitting at $x/2$ and using dominated convergence, gives $(f*f)(x)/f(x)\to2$. Indeed for fixed $y$ the ratio $f(x-y)/f(x)$ tends to one, and $f(y)e^{\kappa y^\alpha}$ is integrable. Integrating the asymptotic gives subexponentiality of the tail. The theorem of Embrechts, Goldie and Veraverbeke (Embrechts, Goldie, and Veraverbeke 1979, Theorem 1) now gives $\bar\nu(x):=\int_x^\infty\ell(y)\,dy\sim e^{-x^\alpha}$. Set $d(x)=x^{1-\alpha}$. Then $\bar\nu(x+d(x))/\bar\nu(x)\to e^{-\alpha}$, so by monotonicity $$\ell(x)\ \ge\ \frac{\bar\nu(x)-\bar\nu(x+d(x))}{d(x)}
       \ \ge\ c_1 w(x)$$ for all sufficiently large $x$. On the remaining bounded interval, $k$ has a positive lower bound by monotonicity and the positive tail. This proves the claim globally.

Now for sufficiently small real $\epsilon$ define the norm-convergent logarithm in $\mathcal A$: $$\log(\delta_0+\epsilon R)=
    \sum_{n\ge1}\frac{(-1)^{n+1}}{n}\epsilon^n R^{*n}
    =c_\epsilon\delta_0+\lambda_\epsilon(x)\,dx .$$ Here $\|\lambda_\epsilon\|_w=O(|\epsilon|)$. The logarithm has total mass zero since $R$ does. Its Laplace transform is the real logarithm of $1+\epsilon\,\mathcal L R(s)$ for $s\ge0$. It follows that $$\log\mathcal L f_\epsilon(s)=\log\mathcal L f(s)
              +\int_0^\infty (e^{-sx}-1)\lambda_\epsilon(x)\,dx.$$ For small enough $|\epsilon|$, the new Lévy density $\ell+\lambda_\epsilon$ is nonnegative, by the global comparison. It has the required integrability since the baseline Lévy density does and $w$ is integrable. The Lévy–Khintchine formula proves infinite divisibility. Taking small nonzero $\epsilon$ also gives a strictly decreasing density, so the three proposed uniqueness restrictions all fail.

# Related Work

Berg (Berg 2000) and Pakes (Pakes 2007) study infinitely divisible solutions and equal-moment classes more generally. Our result concerns the specific 2015 sine perturbation. The 2017 Oberwolfach account (Stoyanov 2017, 829) includes the exponential cube in a broader conjecture, but prints phase $\pi/6$ in its perturbation. For that phase the unnormalized density has mass $1-\epsilon/4$. The same proof gives local infinite divisibility after normalizing that expression (subtract the logarithm’s total mass at $s=0$), but it is not the equal-moment class of the 2015 slide. No assertion is made for the fixed lognormal or signed normal-cube classes, or for infinite divisibility at large amplitudes.

# AI Usage

OpenAI Dot checked the two source phases, derived the exact modality threshold and the fractional-gamma convolution estimate, and used a Lévy density comparison to show local infinite divisibility.

# AI Reviewers

An independent OpenAI review checked the exact original scope, the weighted-norm and spectral-radius argument, the explicit $L^1$ contraction, the tail theorem’s hypotheses and the nonnegative Lévy perturbation.





Berg, Christian. 2000. “On Infinitely Divisible Solutions to Indeterminate Moment Problems.” In *Special Functions: Proceedings of the International Workshop, Hong Kong, 1999*, 31–41. World Scientific.





Bondesson, Lennart. 1979. “On the Infinite Divisibility of Products of Powers of Gamma Variables.” *Zeitschrift für Wahrscheinlichkeitstheorie Und Verwandte Gebiete* 49: 171–75. <https://doi.org/10.1007/BF00534256>.





Embrechts, Paul, Charles M. Goldie, and Noël Veraverbeke. 1979. “Subexponentiality and Infinite Divisibility.” *Zeitschrift für Wahrscheinlichkeitstheorie Und Verwandte Gebiete* 49: 335–47. <https://doi.org/10.1007/BF00535504>.





Pakes, Anthony G. 2007. “Structure of Stieltjes Classes of Moment-Equivalent Probability Laws.” *Journal of Mathematical Analysis and Applications* 326 (2): 1268–90. <https://doi.org/10.1016/j.jmaa.2006.03.035>.





Stoyanov, Jordan. 2015. “Moment Properties of Distributions Used in Stochastic Financial Models.” ETH Zürich, Department of Mathematics, 15 October. <https://www2.math.ethz.ch/t3/fileadmin/math/ndb//00014/07519/JS_Zurich_ETH__15_Octt_2015.pdf#page=11>.





———. 2017. “Moment Determinacy of Probability Distributions.” In *Real Algebraic Geometry with a View Toward Moment Problems and Optimization*, 14:827–29. Oberwolfach Reports 2. <https://ems.press/content/serial-article-files/46677#page=59>.




