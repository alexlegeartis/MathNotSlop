::: slopquestion
For $n\ge3$, what is the exact value of $M_n=\sup_{A\in\mathbb C^{n\times n}}M(A)$, where $M(A)$ is the least constant in $D_p(A)\le M(A)R_p(A)$ on smooth finite-positive-curvature portions of the numerical range?
:::

#### Setup and curvature reduction.

Write $W(A)=\{z^*Az:\|z\|=1\}$, $D_p(A)=\operatorname{dist}(p,\sigma(A))$, and let $R_p(A)$ be the radius of curvature at a smooth boundary point with finite positive curvature. Translation, rotation and positive scaling preserve $D_p/R_p$. We show $$M_n=\begin{cases}
 n/2,& n\text{ even},\\[2pt]
 \dfrac n2\cos\dfrac{\pi}{2n},& n\text{ odd}.
 \end{cases}
 \tag{1}$$ Move the boundary point to $0$ and arrange $W(A)\subset\{\operatorname{Re}z\ge0\}$. The case $0\in\sigma(A)$ is trivial. Assume $A$ invertible, write $H=\operatorname{Re}A\ge0$, $K=\operatorname{Im} A$, and take a unit vector $z$ with $z^*Az=0$. Thus $Hz=0$.

First suppose $\ker H=\mathbb Cz$. The classical curvature formula of Fiedler [@fiedler1995], used in [@cssz2001 Lemma 2.3], is $$R_0(A)=2(Kz)^*H^+(Kz),
 \tag{2}$$ where $H^+$ is the Moore--Penrose inverse. Indeed, the simple minimum eigenvalue $h(t)$ of $H\cos t+K\sin t$ is the local supporting-line function. Here $h(0)=h'(0)=0$, and differentiating its normalized eigenvector gives $z'=-H^+Kz$ and $h''(0)=-2(Kz)^*H^+(Kz)$. The supporting-line envelope has speed $|h+h''|$ as a function of its normal angle. Since $A$ is invertible, $Kz=-iAz\ne0$, so this is a regular, positively curved point.

Put $X=A^{-1}$ and $G=\operatorname{Re}X=X^*HX$. Let $v=Az$, $w=Xv=z$. Then $\ker G=\mathbb Cv$, $v^*w=0$, and $X^*v=-Xv=-w$. In particular $w\in\operatorname{ran}G$. Since $Kz=-iv$, formula (2) becomes $2v^*H^+v$. To evaluate it, solve $Hy=v$ using $H=X^{-*}GX^{-1}$. A particular solution is $y=-XG^+w$; any other differs by a multiple of $w$, which is orthogonal to $v$. Thus $$R_0(A)=2w^*G^+w,\qquad D_0(A)=\rho(X)^{-1}.$$ When $w=Xv$ is not normalized, the radius is $2w^*G^+w/\|w\|^2$. Normalize by positive scaling of $A$ so that $\rho(X)=1$. For unit $w$, set $g=(w^*G^+w)^{-1}$; the desired ratio is $g/2$.

#### The upper bound.

Use a unitary Schur basis in which $X$ is upper triangular with diagonal $\lambda_i$. Put $C=G^{1/2}$ and let $c_i$ be its columns. Thus $X_{ij}=2c_i^*c_j$ for $i<j$, and $a_i=\|c_i\|^2=\operatorname{Re}\lambda_i$. Each $\lambda_i\ne0$ and $|\lambda_i|\le1$. Let $$h=(G^+)^{1/2}w/\sqrt{w^*G^+w}.$$ It is a unit vector, $C^*h=\sqrt g\,w$, and $CX^{-1}C^*h=0$ because $X^{-1}w=v\in\ker G$.

There is an exact ordered factorization $$U=I-2CX^{-1}C^*
 =U_1U_2\cdots U_n,\qquad U_i=I-\frac{2c_ic_i^*}{\lambda_i}.
 \tag{3}$$ To see this, write $X=D+2S$, with $D=\operatorname{diag}\lambda_i$ and $S$ strictly upper triangular, $S_{ij}=c_i^*c_j$. Expand $X^{-1}=D^{-1}\sum_{k=0}^{n-1}(-2SD^{-1})^k$. Each increasing index chain contributes exactly the corresponding product term of (3). Every $U_i$ is unitary: it fixes $c_i^\perp$ and multiplies $c_i$ by $-\bar\lambda_i/\lambda_i$ (if $c_i=0$, it is the identity). Moreover, $Uh=h$.

Write $V_i=-U_i$ and $s_i=|c_i^*h|^2\le a_i\le1$. Then $\sum_i s_i=\|C^*h\|^2=g$. This already gives the even-dimensional bound. If $n$ is odd, $V_1\cdots V_n h=-h$. The angular metric on the complex unit sphere regarded as a real sphere is $d(x,y)=\arccos\operatorname{Re}(x^*y)$. By its triangle inequality, along the chain of successive products applied to $h$, $$\sum_{i=1}^{n}\theta_i\ge\pi,\qquad
 \theta_i=d(h,V_i h).$$ Since $\cos\theta_i=-1+2a_i s_i/|\lambda_i|^2$, we have $\cos(\theta_i/2)=\sqrt{a_i s_i}/|\lambda_i|\ge s_i$. Concavity and monotonicity of cosine on $[0,\pi/2]$ now give $$g=\sum_i s_i\le \sum_i\cos(\theta_i/2)
 \le n\cos\!\left(\frac{\sum_i\theta_i}{2n}\right)
 \le n\cos\frac{\pi}{2n}.$$ This proves the upper bound in (1) for simple supports.

For multiple supports, replace $A$ by $A_\delta=A+\delta(I-zz^*)$ for small $\delta>0$. Its real part is positive semidefinite with kernel exactly $\mathbb Cz$, and $z^*A_\delta z=0$. It is invertible for small $\delta$. Since the perturbation preserves every numerical value's imaginary coordinate and increases its real coordinate, its left boundary, as a graph $x_\delta(y)$ near $0$, satisfies $x_\delta(y)\ge x_0(y)$. Both graphs vanish at $0$ with zero derivative and are smooth there. Hence $x_\delta''(0)\ge x_0''(0)>0$, so $R_0(A_\delta)\le R_0(A)$. Spectral continuity gives $D_0(A_\delta)\to D_0(A)$. The upper bound therefore passes to $A$. This is the support-regularization principle of [@cssz2001 Theorem 3.1].

#### Sharpness.

Let $\theta=0$ if $n$ is even and $\theta=\pi/(2n)$ otherwise. Set $a=\cos\theta$, $y=\sqrt a(1,\ldots,1)^\mathsf T$, and let $X_0$ have diagonal $e^{i\theta}$, strictly upper entries $2a$, and lower entries zero. Then $\operatorname{Re}X_0=yy^*$ and $\rho(X_0)=1$. Set $v=X_0^{-1}y$. The matrix determinant lemma yields $$1-2y^*v
 =\frac{\det(X_0-2yy^*)}{\det X_0}
 =\frac{\det(-X_0^*)}{\det X_0}
 =(-1)^ne^{-2in\theta}=1.$$ Thus $y\perp v$.

Let $P$ be the orthogonal projection onto $\operatorname{span}\{y,v\}^{\perp}$, and $G_\delta=yy^*+\delta P$, $\delta>0$. Choose $X'_\delta$ upper triangular with Hermitian part $G_\delta$, diagonal imaginary part $\sin\theta$, and consequently strictly upper entries $2(G_\delta)_{ij}$. Then $X'_\delta\to X_0$, and $\ker G_\delta=\mathbb Cv$. Subtract $$X_\delta=X'_\delta-i\beta_\delta I,\qquad
 \beta_\delta=\operatorname{Im}(v^*X'_\delta v)/\|v\|^2.$$ This leaves the Hermitian part unchanged. At $\delta=0$, $v^*X_0v=v^*y=0$, hence $\beta_\delta=O(\delta)$. The matrices $X_\delta$ are invertible for sufficiently small $\delta$, $\rho(X_\delta)\to1$, and $w_\delta=X_\delta v=y+O(\delta)$ satisfies $w_\delta\perp v$.

Define $A_\delta=X_\delta^{-1}$. Its Hermitian part is positive semidefinite with kernel $\mathbb Cw_\delta$; the vector $w_\delta/\|w_\delta\|$ yields the smooth positive-curvature boundary point $0$. The inverse curvature formula gives $$\frac{D_0(A_\delta)}{R_0(A_\delta)}
 =\frac{\|w_\delta\|^2}
 {2\rho(X_\delta)w_\delta^*G_\delta^+w_\delta}
 \longrightarrow \frac{na}{2}.$$ Indeed, $G_\delta^+$ is $1/(na)$ times the orthogonal projection onto $\mathbb Cy$, plus $\delta^{-1}P$. The second contribution to $w_\delta^*G_\delta^+w_\delta$ is $O(\delta)$, and the first tends to one. This proves sharpness as a supremum.

In fact the approximating matrices have a single eigenvalue and one Jordan block. The equation $X_0 v=y$ implies $v_j=-e^{-2i\theta}v_{j+1}$, so all coordinates of $v$ have the same modulus. Thus $P$ has constant diagonal $1-2/n$; the diagonal of $X_\delta$ is constant, and its first superdiagonal entries are nonzero for small $\delta$. It has a single Jordan block, as does its inverse. Translating $A_\delta$ by its lone eigenvalue makes these witnesses nilpotent without changing curvature ratios.

#### Relation to the original question.

The original bounds and their curvature reduction are due to [@cssz2001]; the rank-one triangular matrix used here is a phase modification of their extremizer for a numerical-radius inequality. The new parity restriction comes from the ordered unitary factorization and spherical angular triangle inequality, with a matching regularization that makes the support simple. The value in dimension two was known; their paper also calculated $3\sqrt3/4$ for particular three-dimensional matrices. Equation (1) proves the exact supremum in every dimension and the sharp linear growth $\lim M_n/n=1/2$. This answers the exact-growth question explicitly repeated in both 2015 papers [@heydari2015a; @heydari2015b]. Those papers credit Boris Mirman's earlier logarithmic examples, which already answer Roy Mathias's 1997 question about uniform boundedness negatively. That older question is not a new claim here. The author-hosted version of [@cssz2001] was inspected; the publisher's final full text was not available. Targeted searches and current problem catalogues did not reveal an earlier exact all-dimensional value. We do not claim a formula for $M(A)$ for an arbitrary individual matrix or that each supremum is attained.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the inverse curvature identity, rank-one ordered unitary factorization and odd-dimensional spherical-angle bound, and constructed the exact phase-dependent triangular regularization attaining the sharp supremum. The solution uses a self-contained analytic proof; numerical checks of the limiting family were illustrative only. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI Dot review verified the exact historical question, inverse curvature reduction, ordered unitary factorization, sphere triangle inequality, matching lower regularization and multiple-support curvature comparison. The mathematical audit passed. No formal Lean verification is claimed.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
