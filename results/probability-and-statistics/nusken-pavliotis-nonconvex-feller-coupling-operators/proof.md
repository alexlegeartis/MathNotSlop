# Nonconvexity of Feller Coupling Operators (2018)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

In [*Constructing Sampling Schemes via Coupling: Markov Semigroups and Optimal Transport*](https://arxiv.org/pdf/1806.11026v1#page=10), Nüsken and Pavliotis (2018), Conjecture 11 asks whether the set $\mathcal G$ of coupling operators is convex. The [2019 journal version, p. 334](https://www.ma.imperial.ac.uk/~pavl/NuskenPavliotis2018.pdf#page=11) repeats the question.

Definition 6 requires single-coordinate test annihilation and generator closure on the intersection of the marginal tensor domains with the coupling domain. Remark 7 specifies the restriction to $C_0$. We use two identical planar OU marginals and the same domain at both endpoints.

## The construction

Fix the planar OU generator

$$
Lf(x)=-x\cdot\nabla f(x)+\tfrac12\Delta f(x).
$$

The Gaussian OU semigroup is rich Feller with smooth compact core (the direct resolvent and cutoff proof is in the LaTeX note).

Put $m=(x+y)/2$, $d=(x-y)/2$, $s=|d|^2$. For $d\ne0$ let $P(d)=I-dd^T/|d|^2$ be the tangent-line orthogonal projection. Choose a smooth cutoff $0\le\chi\le1$ supported in $(1/8,3/8)$, equal to one on $[3/16,5/16]$, and put

$$
s_*=\tfrac14,\quad c=\tfrac18,\quad\varepsilon=\tfrac1{16},\qquad h(s)=c\,\operatorname{sgn}(s-s_*)\sqrt{|s-s_*|},
$$

$$
b_\pm(s)=\chi(s)(2s+h(s)\pm\varepsilon),\qquad b_0=(b_++b_-)/2.
$$

The support bounds give $0\le b_j<7/8<1$; the functions vanish near zero and outside a bounded interval and are smooth except possibly at $s_*$. Define

$$
C_j^D(d)=b_j(s)P(d),\qquad C_j^M(d)=I-C_j^D(d)
$$

with $C_j^D(0)=0$. Both are nonnegative continuous bounded matrices and $C_j^M$ is uniformly positive definite. The formal joint operators are

$$
A_j=-m\cdot\nabla_m-d\cdot\nabla_d+
\tfrac12 C_j^M:D_{mm}^2+\tfrac12 C_j^D:D_{dd}^2.\tag{1}
$$

There is no mixed $(m,d)$ covariance. In $(x,y)$ variables, both marginal covariance matrices are $C_j^M+C_j^D=I$, their drifts are $-x,-y$, and the cross covariance is $C_j^M-C_j^D=I-2b_j(s)P(d)$. Consequently

$$
A_j=L_x+L_y+\Gamma_j,\qquad
\Gamma_j=(I-2b_j(s)P(d)):D_{xy}^2.\tag{2}
$$

The $\Gamma_j$ vanish on single-coordinate tests, and $\Gamma_0=(\Gamma_++\Gamma_-)/2$ on the common domain.

For radial tests, $P(d)d=0$ and $\operatorname{tr}P=1$ imply

$$
A_j\phi(s)=f_j(s)\phi'(s),\qquad f_j(s)=-2s+b_j(s),
\tag{3}
$$

with zero radial quadratic variation. Write $d=\sqrt{s}\,e(\theta)$ for $s>0$, $e(\theta)=(\cos\theta,\sin\theta)$. The tangent contractions of the Hessians of $s$ and $\theta$ are $2,0$, respectively, so

$$
\begin{aligned}
A_j&=f_j(s)\partial_s+K_j(s),\\
K_j(s)&=-m\cdot\nabla_m
+\tfrac12(I-b_j(s)P(e(\theta))):D_{mm}^2
+\frac{b_j(s)}{2s}\partial_{\theta\theta}.
\end{aligned}\tag{4}
$$

The quotient vanishes near zero.

## Endpoint Feller generators

For $j=+,-$, the scalar ODE $s'=f_j(s)$ has unique global nonnegative solutions. Near the cusp $s_*$ on the plateau $f_j=h\pm\varepsilon$ is bounded away from zero since $|h|\le1/32$, so separation of variables proves uniqueness there; elsewhere $f_j$ is smooth. Linear growth gives global existence, and $s'\ge-2s$ gives positivity of initially positive solutions at finite times. Near zero the flow is $s_t=e^{-2t}s$. Continuous dependence on initial conditions follows from compact-interval boundedness/equicontinuity, the integral equation and uniqueness. Write $s_t=\varphi^j_t(s)$.

For independent real and planar Brownian motions $W,B$, construct

$$
\begin{aligned}
\Theta_t&=\theta+\int_0^t\sqrt{b_j(s_v)/s_v}\,dW_v,\\
D_t&=\sqrt{s_t}\,e(\Theta_t),\\
M_t&=e^{-t}m+\int_0^te^{-(t-v)}
(I-b_j(s_v)P(e(\Theta_v)))^{1/2}\,dB_v.
\end{aligned}\tag{5}
$$

At zero use $D_t=0$ and matrix root $I$; near zero the angle is constant and $D_t=e^{-t}d$. The flow property and independent increments give a Markov process. Itô's formula, with $s'_t=-2s_t+b_j(s_t)$, gives $dD_t=-D_t\,dt+\sqrt{b_j(s_t)}e^\perp(\Theta_t)dW_t$. The cross variation with $M$ is zero. Both $M+D$ and $M-D$ have continuous martingale part with bracket $tI$ and OU drift; by Lévy's characterization they have the prescribed marginal law.

Continuity in probability in initial state follows from the scalar flow and Itô isometry/dominated convergence in (5), using linear motion near zero. The OU marginal tail bound uniformly for $0\le t\le1$ gives preservation of $C_0$; uniform small-time increments on compact sets by bounded covariance and linear drift give strong continuity. Thus $S_t^j$ is Feller with generator $G_j$. Itô's formula on compact smooth $g$ gives $S_t^jg-g=\int_0^t S_v^j A_jg\,dv$, and $A_jg\in C_0$, hence $A_jg=G_jg$.

### A true graph core

Fix $j=+,-$, $\lambda>0$, $g\in C_c^\infty$, and let $u=R_\lambda g$, $v=G_ju=\lambda u-g\in C_0$. We first obtain the regularity needed to approximate the resolvent in graph norm.

On $s>0$, all first and second tangential derivatives in $\theta,m$ are continuous locally, and the $m$ derivatives through order two are globally bounded. Rotational equivariance gives the law

$$
(M_t,D_t)\overset{d}=
(e^{-t}m+R_\theta Z_t(s),
\sqrt{\varphi_t^j(s)}R_\theta e(\beta_t(s))),
$$

where $R_\theta$ is planar rotation, $(Z_t,\beta_t)$ is independent of initial $m,\theta$, and $\beta_t(s)=\int_0^t\sqrt{b_j(s_v)/s_v}\,dW_v$. Conditional on $W$, $Z_t$ has covariance bounded by $I/2$; $s_t\le\max(s,1/2)$. These moment bounds justify differentiating $g$ and the resolvent integral twice in tangential variables, with continuous derivatives by stochastic continuity and higher uniform moments. The $m$ derivatives bring $e^{-t}$ factors, so $\|\nabla_m u\|_\infty\le\|\nabla_m g\|_\infty/(\lambda+1)$. Near zero the Cartesian derivatives follow from linear motion.

In polar coordinates put $w=v-K_j(s)u$, a continuous function. Split $(S_t^ju-u)/t$ into the deterministic radial increment and the tangential increment of $u$ with fixed final radial parameter $\varphi^j_t(s)$. Tangential Itô formula gives limiting quotient $K_j(s)u$, by continuous local tangential derivatives and coefficients; stopping in a larger compact neighborhood contributes $o(t)$ because displacement moments are $O(t^{p/2})$, $p>2$. Thus the right derivative along the deterministic flow is the continuous $w=v-K_j(s)u$, and

$$
u(\varphi_t^j(s),\theta,m)-u(s,\theta,m)
=\int_0^t w(\varphi_a^j(s),\theta,m)\,da.
$$

When $f_j(s)\ne0$, change variables by separation of the scalar flow to obtain the ordinary continuous derivative $\partial_su=w/f_j$ (including near the cusp). At a zero of $f_j$ the flow is constant, so $w=0$.

Away from the cusp on compact intervals, the identity

$$
f_j\partial_su=w\tag{6}
$$

holds distributionally. Integrate by parts on each component of the open set $f_j\ne0$: the internal boundary terms vanish since $f_j=0$ there and $u$ is continuous. The sum is absolutely convergent by boundedness of $w,u,f'_j$ on the compact interval. On the zero set $w=0$ and $f'_j=0$ almost everywhere. Thus $\int w\eta=-\int u(f_j\eta)'$ for every compact smooth test $\eta$, also with tangential variables as parameters. Near $d=0$ the Cartesian drift $-d\cdot\nabla_d$ has the analogous continuous distributional identity, either by its explicit scalar linear flow or by direct smoothness of $u$ in that region.

Use smooth product cutoffs $\kappa_R$ in $m$ and the radial $d$ variable, equal to one on the product of radius-$R$ disks, supported on radius-$2R$ disks, with derivatives through orders 1,2 bounded by $C/R,C/R^2$. Write $u_R=\kappa_Ru$. Its continuous differential image in the above distributional sense is

$$
v_R=\kappa_Rv+(A_j\kappa_R)u+
(\nabla_m\kappa_R)^TC_j^M\nabla_m u.
$$

There is no $d$-diffusion cross term because the tangent projection annihilates the radial gradient of $\kappa_R$. The linear drift acting on these cutoffs is uniformly bounded, derivative supports escape to infinity, and $\nabla_m u$ is bounded. Hence $(u_R,v_R)\to(u,v)$ uniformly.

For fixed $R$, split by smooth radial cutoffs near zero ($b_j=0$), the cusp ($f_j\ne0$), and the rest of the compact annulus. Differential images sum to $v_R$. Smooth each piece with graph convergence:

- On the cusp annulus, the radial first derivative and all needed tangential derivatives are continuous, so ordinary convolution in $s,m$ and periodic convolution in $\theta$ work.
- Away from the cusp and zero, $a=f_j$ is Lipschitz on a slightly larger interval. For a continuous compact function $p$ with continuous distributional $a\partial_sp$, radial mollification satisfies $a\partial_s(p*\rho_\delta)-(a\partial_sp)*\rho_\delta\to0$ uniformly. Indeed the commutator is

  $$
  \int(a(s)-a(s-z))p(s-z)\rho_\delta'(z)\,dz
  +\int a'(s-z)p(s-z)\rho_\delta(z)\,dz.
  $$

  It vanishes for constant $p$, so subtract $p(s)$ from $p(s-z)$. Lipschitz continuity of $a$ and the uniform bound on $\int|z||\rho_\delta'(z)|dz$ bound it by a constant times the modulus of continuity of $p$ on the mollifier support. This works uniformly in the tangential variables. Tangential derivatives commute with radial convolution and converge uniformly. Further tangential convolution with the radial smoothing fixed approximates every term, since $f_j$ depends only on $s$. The smooth functions are smooth in Cartesian variables as well because their support stays in an annulus.
- Near the origin use Cartesian convolution in $d,m$. The analogous first-order commutator for the smooth drift $-d\cdot\nabla_d$ follows componentwise from the same estimate, and the second-order term has only continuous $m$ derivatives. For sufficiently small mollifier, the support remains where $b_j=0$.

Summing the pieces and using a diagonal choice yields $u_\ell\in C_c^\infty$ with $(u_\ell,A_ju_\ell)\to(u,v)$ uniformly. The resolvent maps $C_0$ continuously into $D(G_j)$ in graph norm, and $C_c^\infty$ is dense in $C_0$; hence these resolvent vectors are graph dense. Since $G_j$ is closed and extends $A_j$, the graph closure of $A_j$ on $C_c^\infty$ equals $G_j$.

### The exact common tensor domain

Let $\mathcal T$ be the span of $F(x)H(y)$ for $F,H\in C_c^\infty(\mathbb R^2)$. It is graph dense in the smooth compact core: extend a compact test by zero periodically in a larger product of boxes, approximate in $C^2$ by finite trigonometric polynomials using rapid Fourier coefficient decay, then multiply by smooth product cutoffs equal to one on the support. These are finite sums of smooth compact tensors (take real and imaginary parts), supported in a fixed compact set and converging with derivatives through order two. Thus differential images converge as well.

Define (2) for both endpoints on the common domain

$$
\mathcal D=\mathcal T+\{F(x)+H(y):F,H\in C_c^\infty(\mathbb R^2)\}
\subset\mathcal B_b(\mathbb R^4).
$$

The operators have bounded continuous values and annihilate single-coordinate tests. Because $F(x)+H(y)\in C_0$ forces $H=F=0$ by sending either coordinate to infinity, $\mathcal D\cap C_0=\mathcal T$. The required intersection with the tensor product of marginal generator domains is exactly $\mathcal T$: every smooth compact factor belongs to its generator domain, and the restriction within $\mathcal D\cap C_0$ cannot be larger. On this intersection $L_x+L_y+\Gamma_j$ has graph closure $G_j$, by the established tensor core. Hence $\Gamma_+,\Gamma_-\in\mathcal G$ under Definition 6 and Remark 7.

## Failure of the mean

Suppose a conservative Feller generator extended $A_0$ on $\mathcal T$. Closedness and the $C^2$ tensor approximation above force it to extend $A_0$ on all compact smooth tests. The càdlàg Feller process solves the ensuing local martingale problem.

To exclude jumps, stop on leaving a bounded rational ball $U$ whose closure lies in a larger rational ball $V$. Nonnegative compact smooth tests supported off $\overline U$ have $A_0F=0$ on $U$; their stopped expectations are zero. Countably many tests positive outside $V$ exclude exit jumps there. Any finite càdlàg jump would be such an exit for suitable $U,V$ after a rational starting time, using the left limit and the Markov property. Localized coordinate and product tests give (1)'s semimartingale drift and covariation; the two marginals are OU and $s$ obeys (3) without martingale noise. Conservativity is part of the source's $E$-valued Markov convention (Definition 1), and Proposition 8 also gives conservative prescribed marginal laws for a Definition 6 closure.

On the plateau, $f_0=h$; take initial states $m=0$, $d=\sqrt{s_*\pm\eta}(1,0)$, $0<\eta<1/1024$. Each deterministic solution is unique on its side and in the plateau:

$$
s_t^\pm=s_*\pm(\sqrt\eta+ct/2)^2.
$$

For $t\le1$ its displacement is at most $(1/32+1/16)^2=9/1024<1/16$, so the solution remains in the plateau. Its two limits at time one are $s_*\pm1/256$ as $\eta\downarrow0$.

Take smooth compact $0\le q\le1$ zero near the minus limit and one near the plus limit, and smooth compact $0\le\psi(m)\le1$ equal to one on $|m|\le3$. The test $F(m,d)=\psi(m)q(|d|^2)$ belongs to $C_0(\mathbb R^4)$. For small enough $\eta$, its time-one expectation from the minus initial state is zero. From the plus initial state it is at least $\mathbb P(|M_1|\le3)$. By the OU marginal second moments,

$$
\mathbb E|M_1|^2\le\tfrac12(\mathbb E|X_1|^2+\mathbb E|Y_1|^2)
=e^{-2}(s_*+\eta)+(1-e^{-2})<2.
$$

Hence the expectation from the plus state is at least $1-2/9>0$. The initial points on both sides converge to the same point, which contradicts Feller continuity. No conservative Feller extension of $A_0$ exists, so $\Gamma_0\notin\mathcal G$.

This proves the full negative answer to Conjecture 11. Both endpoints are actual generators on the same core; the failure is stronger than nonuniqueness of the martingale problem at the cusp.

## Related work and scope

Credit [Chen (2005), Definition 2.7](https://doi.org/10.1007/b138904) for coupling-operator marginality; his C2.18 and Open Problem 2.19 are distinct. [Nüsken's 2018 thesis](https://doi.org/10.25560/63868) discusses the framework. Tangential deterministic-distance techniques are prior: [Kendall (2009), p.69](https://doi.org/10.1214/ECP.v14-1417) credits an Émery radial construction, and [Pascu–Popescu (2016)](https://doi.org/10.1016/j.spa.2015.09.014), [Pascu–Popescu (2018), Theorem 2](https://doi.org/10.1007/s10959-017-0781-1) develop Brownian deterministic-distance couplings. The new ingredient is averaging autonomous OU endpoints whose relative radial motion has opposite signs and a repelling cusp in the mean, with a rigorous common graph core. See [Kühn (2018)](https://doi.org/10.1214/18-EJP142) for the martingale-problem/Feller distinction. We answer only C11, not C17 or other source questions.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the exact original question, the complete construction and generator-core argument, and the relevant prior work.
