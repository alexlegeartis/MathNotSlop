# Infinite divisibility of sinusoidal lognormal perturbations (2015)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question
In his ETH Zürich lecture on 15 October 2015, Stoyanov defined the class of densities below on slide 5 of [*Moment Properties of Distributions Used in Stochastic Financial Models*](https://www2.math.ethz.ch/t3/fileadmin/math/ndb/00014/07519/JS_Zurich_ETH__15_Octt_2015.pdf#page=5), with $|\varepsilon|\leq1$ and $X_\varepsilon$ having density $f_\varepsilon$. Slide 6 states:

> *Conjecture: All $X_\varepsilon$, $\varepsilon\ne0$, are not inf.div.*

The slide also asks whether an absolutely continuous unimodal law with the standard lognormal moments must be lognormal, and asserts that every nonzero perturbation has infinitely many modes. The earlier Remark 3 of [Stoyanov (2004), p. 293](https://doi.org/10.1239/jap/1082552205) asks about infinite divisibility in this class. In its broader reading as a request to determine the infinitely divisible members, that question is not settled in full here. The following theorem completely refutes the explicit universal conjecture of 2015. The same example answers the linked unimodal uniqueness question of [Stoyanov (2014), slide 18, Question 5](https://www.mathnet.ru/PresentFiles/9529/stpeter_10_oct_2014.pdf#page=18).

## Theorem
Put $a=2\pi$, $C=\cosh(a\pi)$, $S=\sinh(a\pi)$ and
$$
 \varepsilon_*=\frac{1}{C+2S}
   =\frac{1}{\cosh(2\pi^2)+2\sinh(2\pi^2)}.
$$
For $|\varepsilon|\leq1$, the function
$$
 f_\varepsilon(x)=\frac{1}{\sqrt{2\pi}x}
 e^{-(\log x)^2/2}(1+\varepsilon\sin(a\log x)),\qquad x>0,
$$
is a probability density, with all nonnegative integer moments $e^{k^2/2}$. The density is hyperbolically completely monotone (HCM) if and only if $|\varepsilon|\leq\varepsilon_*$.

For $|\varepsilon|\leq\varepsilon_*$ the density is strictly unimodal and defines a generalized gamma convolution, hence an additively infinitely divisible law. For every $|\varepsilon|<1$ the density has only finitely many local maxima. At $\varepsilon=\pm1$ the density has infinitely many local maxima, and the laws are not infinitely divisible.


In particular $\varepsilon_*/2>0$ (the threshold is approximately $1.7835\cdot10^{-9}$) gives a nonlognormal, infinitely divisible and strictly unimodal law with exactly the standard lognormal moments. Non-HCM does not imply non-infinite-divisibility: the theorem leaves open $\varepsilon_*<|\varepsilon|<1$ for additive infinite divisibility.

## Proof
### Moments.
With $t=\log x$, the contribution of the sine term to the moment of order $k\geq0$ is
$$
 \operatorname{Im}\frac1{\sqrt{2\pi}}\int_{\mathbb R}
 e^{-t^2/2+(k+ia)t}\,dt
 =e^{(k^2-a^2)/2}\sin(ka)=0 .
$$
This classical calculation gives the moments and normalization, and $\varepsilon\ne0$ changes the density on a set of positive measure.

### The analytic HCM condition.
A function $h$ on $(0,\infty)$ is HCM if $h(uv)h(u/v)$ is completely monotone as a function of $v+v^{-1}$ for every $u>0$. Completely monotone functions are Laplace transforms of nonnegative measures. The classical HCM representation of [Bondesson and Simon (2018), Eq. (7)](https://arxiv.org/pdf/1604.05267#page=4) expresses a positive such function as
$$
 h(x)=Kx^{\beta-1}h_1(x)h_2(1/x),
 \qquad -(\log h_j)'=g_j,
$$
where each $g_j$ is a Stieltjes function, of the form
$$
 g(z)=b+\int_{[0,\infty)}\frac{\mu(dt)}{z+t},
 \quad b\geq0,\quad\mu\geq0,\quad
 \int_{[0,\infty)}\frac{\mu(dt)}{1+t}<\infty .
$$
Consequently $R(x)=-xh'(x)/h(x)$ has a holomorphic extension to the slit plane $\mathbb C\setminus(-\infty,0]$, given by
$$
 R(z)=1-\beta+zg_1(z)-z^{-1}g_2(z^{-1}),
 \qquad \operatorname{Im} R(z)\geq0\quad(\operatorname{Im}z>0).
$$
Indeed $\operatorname{Im}(z/(z+t))=t\,\operatorname{Im}z/|z+t|^2\geq0$ there, and conjugation gives the required opposite sign for $z^{-1}g_2(z^{-1})$. We use this necessary condition and construct the sufficiency factorization directly.

Positive finite products of $(1+cx)^{-b}$ with $b,c>0$ are HCM, as are their positive pointwise limits. The class is closed under products, dilation, replacing $x$ by $1/x$, and multiplication by $x^\beta$ for any real $\beta$. A nonzero continuous HCM function cannot have an interior positive-real zero: its hyperbolic product would vanish at a point of $(2,\infty)$, contrary to strict positivity of a nonzero completely monotone function. Finally an HCM probability density defines a generalized gamma convolution and hence an infinitely divisible law ([Bondesson (1992)](https://doi.org/10.1007/978-1-4612-2948-3); [Bosch (2015)](https://www.math.uni.wroc.pl/~pms/files/35.2/Article/35.2.2.pdf)).

### The boundary minimum.
For $|\varepsilon|<1$, the negative logarithmic derivative is
$$
 R_\varepsilon(x)=-\frac{xf_\varepsilon'(x)}{f_\varepsilon(x)}
 =1+\log x-a\varepsilon
           \frac{\cos(a\log x)}{1+\varepsilon\sin(a\log x)} .
$$
It suffices first to take $\varepsilon\geq0$: the identity
$$
 f_{-\varepsilon}(x)=e^{5/8}x^{1/2}f_\varepsilon(e^{1/2}x)
$$
and the HCM closure properties give symmetry of HCM membership. Using the principal logarithm, the same formula defines $R_\varepsilon(z)$ off the negative real axis wherever the denominator is nonzero.

Suppose $0\leq\varepsilon<C^{-1}$. On the closed strip $|\operatorname{Im}w|\leq\pi$ both $|\sin(aw)|$ and $|\cos(aw)|$ are at most $C$. Thus the denominator is bounded away from zero, and $R_\varepsilon$ is holomorphic on the slit plane, with continuous boundary values on its cut away from zero. Uniformly at zero and infinity, $R_\varepsilon(z)=1+\log z+O_\varepsilon(1)$.

For $t>0$ put $s=\sin(a\log t)$. At $z=-t+i0$ the two trigonometric functions in the quotient are
$$
 sC+i\cos(a\log t)S,\qquad
 \cos(a\log t)C-isS .
$$
Multiplication by the conjugate denominator gives
$$
\begin{aligned}
 D(s)&=1+2\varepsilon Cs+\varepsilon^2(S^2+s^2),\\
 \operatorname{Im}R_\varepsilon(-t+i0)
 &=\pi+\frac{a\varepsilon S(s+\varepsilon C)}{D(s)} .
\end{aligned}
$$
For $\varepsilon>0$, the correction is nonnegative when $s+\varepsilon C\geq0$. On $[-1,-\varepsilon C)$ the magnitude of the negative numerator decreases and $D(s)$ increases, since $D'(s)=2\varepsilon(C+\varepsilon s)>0$. The smallest boundary value is therefore
$$
 \inf_{t>0}\operatorname{Im}R_\varepsilon(-t+i0)
 =\pi-\frac{a\varepsilon S}{1-\varepsilon C}.
$$
The same formula holds at $\varepsilon=0$. It is nonnegative exactly when $\varepsilon\leq\varepsilon_*$, which is strictly below $C^{-1}$.

### Sufficiency, including equality.
For $0\leq\varepsilon\leq\varepsilon_*$ set
$$
 \rho(t)=\frac{1}{\pi}\operatorname{Im}R_\varepsilon(-t+i0)\geq0 .
$$
This is bounded and continuous. A subtracted Cauchy formula yields
$$
 R_\varepsilon(z)=R_\varepsilon(1)+
 \int_0^\infty \left(\frac1{1+t}-\frac1{z+t}\right)\rho(t)\,dt .
\tag{1}
$$
For completeness, integrate
$R_\varepsilon(\zeta)((\zeta-z)^{-1}-(\zeta-1)^{-1})$
over a positively oriented keyhole contour about the cut, with radii $r$ and $M$. The outer arc is $O(\log M/M)$ and the inner arc $O(r|\log r|)$ by the preceding uniform bound. The two banks combine to give the jump $2i\,\operatorname{Im}R_\varepsilon(-t+i0)$ multiplied by $(1+t)^{-1}-(z+t)^{-1}$. Taking the limit gives (1), since the integrand is bounded at zero and $O(t^{-2})$ at infinity. On finite annuli the limits to both banks are justified by continuity.

Define Stieltjes functions
$$
 g_1(x)=\int_1^\infty\frac{\rho(t)}{t(x+t)}\,dt,\qquad
 g_2(x)=\int_1^\infty\frac{\rho(1/t)}{t(x+t)}\,dt .
$$
Splitting (1) at $1$ and substituting $t\mapsto1/t$ in the lower part gives
$$
 R_\varepsilon(x)=c+xg_1(x)-x^{-1}g_2(1/x),
 \qquad c=R_\varepsilon(1)-g_1(1)+g_2(1).
$$
Here the kernel in the upper part is
$t^{-1}(x/(x+t)-1/(1+t))$; after inversion the lower one is
$t^{-1}(1/(1+t)-1/(1+xt))$.
Writing $\rho_1(t)=\rho(t)$ and $\rho_2(t)=\rho(1/t)$ for $t\geq1$, put
$$
 h_j(x)=\exp\left(-\int_1^\infty
       \frac{\rho_j(t)}{t}\log(1+x/t)\,dt\right),\qquad j=1,2 .
$$
The integrals converge since $\log(1+x/t)\leq x/t$; differentiation under the integral gives $-(\log h_j)'=g_j$. By truncation and positive Riemann sums, each $h_j$ is a pointwise limit of HCM products. The function $x^{-c}h_1(x)h_2(1/x)$ is HCM and has the same negative logarithmic derivative multiplied by $x$ as $f_\varepsilon(x)$. The two functions are therefore proportional on $(0,\infty)$. This proves HCM for every $0\leq\varepsilon\leq\varepsilon_*$, including equality. By symmetry, it holds throughout the stated signed interval.

### Necessity outside the interval.
If $\varepsilon_*<\varepsilon<C^{-1}$, the boundary minimum is negative. By continuity, some point of the upper half-plane has negative imaginary part, contradicting the necessary HCM condition. Identity of the explicit $R_\varepsilon$ with the holomorphic extension follows from equality on the positive real axis.

For $C^{-1}\leq\varepsilon<1$ put
$\theta_0=a^{-1}\operatorname{arcosh}(1/\varepsilon)\in(0,\pi]$.
Choose $b$ with $\sin(ab)=-1$ and consider $z=e^{b+i\theta}$, $0<\theta<\theta_0$. Then
$$
 \operatorname{Im}R_\varepsilon(z)
  =\theta-\frac{a\varepsilon\sinh(a\theta)}
                {1-\varepsilon\cosh(a\theta)}
      \longrightarrow-\infty\quad(\theta\uparrow\theta_0).
$$
The explicit expression is holomorphic throughout the sector $|\operatorname{Im}\log z|<\theta_0$, so it agrees with any HCM extension there. This again contradicts the necessary condition. At $\varepsilon=1$ the density has positive-real zeros and is positive between them, hence cannot be HCM. The negative amplitudes follow by the symmetry identity; this finishes the exact HCM characterization.

### Modality.
For $|\varepsilon|<1$,
$$
 \frac{d}{dt}\log f_\varepsilon(e^t)
 =-1-t+a\varepsilon\frac{\cos(at)}{1+\varepsilon\sin(at)} .
$$
The last term is bounded by $a|\varepsilon|/(1-|\varepsilon|)$ in absolute value. All zeros of the derivative lie in a compact interval. The derivative is real analytic and not identically zero, hence has only finitely many zeros there. This proves the finite-mode assertion. For $\varepsilon=\pm1$ the zeros of $f_\varepsilon$ form a doubly infinite geometric progression, and each interval between consecutive zeros contains a positive local maximum.

For $0\leq\varepsilon\leq\varepsilon_*$, differentiating (1) gives
$$
 R_\varepsilon'(x)=\int_0^\infty\frac{\rho(t)}{(x+t)^2}\,dt>0 .
$$
Strictness follows because $\rho$ is nonnegative and continuous and is positive at a phase with $s=0$. On $(0,\infty)$ the trigonometric correction is bounded, so the limits of $R_\varepsilon$ at zero and infinity are $-\infty$ and $+\infty$, respectively. Its unique zero is the unique mode, with the density strictly increasing before it and strictly decreasing after it. For negative amplitudes use $R_{-\varepsilon}(x)=R_\varepsilon(e^{1/2}x)-1/2$, which follows from the symmetry identity. This proves strict unimodality throughout the HCM range.

### The endpoints.
The original lecture already states that $\varepsilon=\pm1$ are not infinitely divisible. Here is a short proof. Suppose such a law on $[0,\infty)$ were additively infinitely divisible. By the usual subordinator Lévy–Khintchine representation (Sato, *Lévy Processes and Infinitely Divisible Distributions*, 1999), its Laplace transform $L$ satisfies
$$
 -L'(s)=L(s)\left(d+\int_{(0,\infty)}y e^{-sy}\nu(dy)\right),
$$
where $d\geq0$ and $\nu$ is the Lévy measure. The finite first moment gives $\int y\nu(dy)<\infty$. Uniqueness of Laplace transforms for finite measures implies, with the density extended by zero to $x\leq0$,
$$
 xf_\varepsilon(x)=df_\varepsilon(x)
       +\int_{(0,\infty)}f_\varepsilon(x-y)y\,\nu(dy).
$$
This identity holds everywhere on $(0,\infty)$: the extended density is bounded and uniformly continuous, so convolution with the finite measure $y\nu(dy)$ is continuous. At a zero $z_n$ of the density, the integrand is strictly positive for $0<y<z_n-z_{n-1}$, where $z_{n-1}$ is the preceding zero. Thus $\nu((0,z_n-z_{n-1}))=0$. As the gaps of the geometric progression tend to infinity, $\nu=0$. The law would then be a point mass at $d$, a contradiction.
□

## Related work
The equal-moment construction is classical; see Heyde [(1963)](https://doi.org/10.1111/j.2517-6161.1963.tb00521.x) and Stoyanov [(2004)](https://doi.org/10.1239/jap/1082552205). Infinite divisibility of the ordinary lognormal is due to Thorin [(1977)](https://doi.org/10.1080/03461238.1977.10405635), and its HCM representation is part of Bondesson's theory [(1992)](https://doi.org/10.1007/978-1-4612-2948-3). The theorem above uses the Stieltjes-function description of HCM in [Bondesson and Simon (2018), Eq. (7)](https://arxiv.org/pdf/1604.05267#page=4); analytic tests of HCM for other distributions also appear in [Bosch (2015)](https://www.math.uni.wroc.pl/~pms/files/35.2/Article/35.2.2.pdf).

Nonuniqueness among infinitely divisible laws with lognormal moments was already established by Berg [(2000)](https://doi.org/10.1142/9789812792303_0003), as acknowledged on [slide 6 of *Moment Properties of Distributions Used in Stochastic Financial Models*](https://www2.math.ethz.ch/t3/fileadmin/math/ndb/00014/07519/JS_Zurich_ETH__15_Octt_2015.pdf#page=6). Pakes [(2007), §§3–4, especially Theorems 4.1 and 4.2](https://www.sciencedirect.com/science/article/pii/S0022247X06002873) studied both the standard sine perturbation and other Stieltjes classes. In §3 he computes the moments and log-moments of the sine class. In §4 he gives HCM representations for the lognormal and Berg densities, yielding one-sided Stieltjes classes with infinitely divisible endpoints. Theorems 4.1 and 4.2 also establish two-sided classes
$$
 (1-\eta)f_L(x;0,\sigma)+\eta f_B(x;c,0),
 \qquad -1\leq\eta\leq1 ,
$$
for appropriate parameters (large $\sigma$ when $1/2<c<1$, and sufficiently small $\sigma$ when $0\leq c<1$). The Berg endpoint is infinitely divisible; not all mixtures are asserted to be so. These results already refute a general non-infinite-divisibility claim for arbitrary Stieltjes perturbations, as in the broader Question 3 of [Stoyanov (2014), slide 18](https://www.mathnet.ru/PresentFiles/9529/stpeter_10_oct_2014.pdf#page=18).

The prescribed sine class is different from the affine Berg–lognormal classes. Indeed, the Berg density of [Pakes (2007), Eqs. (3.13)–(3.14)](https://www.sciencedirect.com/science/article/pii/S0022247X06002873) has a theta-product denominator: for $q=e^{-\sigma^2}$ it is proportional to $x^{c-1}/L(xe^{-\mu}q^{-c})$, with
$$
 L(y)=\prod_{n=0}^{\infty}
 (1+\sqrt q\,yq^n)(1+\sqrt q\,q^n/y)(1-q^{n+1}).
$$
Its ratio to the lognormal density, continued in the variable $w=\log x$, is meromorphic with poles at logarithms of negative-real zeros of the denominator. The numerator is nonvanishing there. In contrast, the sine perturbation ratio $1+\varepsilon\sin(2\pi w)$ is entire. No nontrivial affine mixture with a Berg density in those classes can coincide with the prescribed sine perturbation. The result here determines its exact HCM range, which is sufficient to refute the later class-specific conjecture. Stoyanov again raised the non-infinite-divisibility question in a report [(2017), p. 829, §6](https://ems.press/content/serial-article-files/46677#page=59) for three different Stieltjes classes; we make no assertion about the other classes.

## AI Usage
OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers
An independent OpenAI Dot reviewer checked the mathematical proof, the original question and the related literature within the stated scope.
