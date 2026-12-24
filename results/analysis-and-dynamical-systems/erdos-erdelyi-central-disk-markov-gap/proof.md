-2.8ex -0.8ex -.2ex 1.45ex .2exStatement The conjecture is posed by
Erdős in Erdélyi [@erdelyi Section 9, p. 334]. Write
$\|p\|=\max_{[-1,1]}|p|$. The paper establishes the order of magnitude
under constrained zeros, but for small $r$ its bound does not improve
the classical coefficient one.

::: theorem
**Theorem 1**. *For every $0<r<1$ there are $c(r)<1$ and $n_0(r)$ such
that every real polynomial of degree at most $n\ge n_0(r)$ without zeros
in $|z|<r$ satisfies $$\|p'\|\le c(r)n^2\|p\|.$$ In fact the limiting
upper ratio is at most $(1-\delta)^2$, with
$\delta=(r/16)^2/(60\log5)>0$.*
:::

-2.8ex -0.8ex -.2ex 1.45ex .2exA harmonic deficit Normalize $\|p\|=1$
and set $t(z)=p(\cos z)$, $h(z)=n^{-1}\log|t(z)|$. The Laurent
polynomial maximum principle gives $h(z)\le|\operatorname{Im}z|$:
multiplying the Laurent polynomial by $e^{inz}$ gives an ordinary
polynomial in $e^{iz}$ bounded by one on the circle, so the upper
half-plane bound follows, and reflection gives the lower one. Put
$R=r/4$ and $\eta=R/4$. On the disk $B(\pi/2,R)$,
$|\cos z|\le\sinh R<r$, so $h$ is harmonic. Since $p$ is real, $h$ is
even in the imaginary coordinate. The harmonic function $H=R-h$ is
positive in that disk and $H(\pi/2)\ge R$.

At $z_0=\pi/2+i\eta$, the Poisson formula on concentric disks of radius
tending to $R$, averaged over opposite imaginary coordinates using
evenness, gives $$H(z_0)\ge\frac{1-(\eta/R)^2}{1+(\eta/R)^2}H(\pi/2).$$
Indeed the average of opposite Poisson kernels with relative radius $a$
is at least $(1-a^2)/(1+a^2)$. Therefore $h(z_0)\le 2R/17<\eta/2$.

In the upper half-plane define $u(z)=\operatorname{Im}z-h(z)\ge0$. It is
superharmonic everywhere (allowing $+\infty$ at zeros), and harmonic on
$B(z_0,\eta)$. Since $u(z_0)\ge\eta/2$, Harnack gives $u\ge\eta/6$ on
the disk of radius $\eta/2$ about $z_0$. The half-plane Green function
$$G(z)=\log\left|\frac{z-\overline z_0}{z-z_0}\right|$$ is at most
$\log5$ on the inner circle, zero on the real line, and tends to zero at
infinity. The superharmonic minimum principle on the exterior of the
smaller disk (truncate at a large radius and let it grow) gives
$u(z)\ge \eta G(z)/(6\log5)$ there. For $-1\le x\le\pi+1$ and
$0<y\le\eta/4$, we are outside this disk and
$$G(x+iy)=\tfrac12\log\left(1+
 \frac{4\eta y}{(x-\pi/2)^2+(y-\eta)^2}\right)
 \ge\eta y/10.$$ The last inequality follows from $\log(1+v)\ge v/(1+v)$
and the denominator after adding $4\eta y$ being less than $10$.
Consequently $$h(x+iy)\le(1-\delta)|y|,
 \qquad \delta=\frac{\eta^2}{60\log5},$$ in that entire strip near
$[0,\pi]$, using real conjugation for negative $y$.

-2.8ex -0.8ex -.2ex 1.45ex .2exEndpoint scaling Consider any extremizing
sequence of admissible polynomials as $n\to\infty$ whose normalized
derivative ratio $\|p'\|/n^2$ approaches a positive limsup. Let
$x_n=\cos\theta_n$ attain the derivative norm. The trigonometric
Bernstein inequality gives $|p'(\cos\theta)|\sin\theta\le n$. After
reflecting $p(x)$ to $p(-x)$ if needed, this implies $\theta_n=O(1/n)$;
the zero-free disk and norm are unchanged. Put $v_n=n\theta_n$. The
entire even functions $F_n(z)=p_n(\cos(z/n))$ satisfy
$|F_n(z)|\le e^{|\operatorname{Im}z|}$, and the improved strip bound
implies on every fixed compact set for sufficiently large $n$ that
$|F_n(z)|\le e^{(1-\delta)|\operatorname{Im}z|}$. Extract a locally
uniformly convergent subsequence, also with $v_n\to v$. The limit $F$ is
even, bounded by one on the real line and of exponential type at most
$1-\delta$. The classical Bernstein inequality for entire functions of
exponential type yields $\|F''\|_{\mathbb R}\le(1-\delta)^2$ [@boas].

Now the normalized derivative ratio is
$$\frac{|p_n'(\cos\theta_n)|}{n^2}
 =\frac{|F_n'(v_n)|}{n\sin(v_n/n)}.$$ For $v\ne0$ this tends to
$|F'(v)/v|\le(1-\delta)^2$ because $F'(0)=0$. For $v=0$, local
convergence of the second derivatives and evenness yield the limit
$|F''(0)|$ (the exact formula at an endpoint follows by differentiating
the cosine twice). This proves the bound on every positive limsup; a
zero limsup is immediate. Choose $c(r)=[1+(1-\delta)^2]/2<1$. The
separate rhombus problem (58), whose sharp growth is known from Halász
[@halasz], is not part of this claim. -2.8ex -0.8ex -.2ex 1.45ex
.2ex\*AI Usage OpenAI Dot developed the harmonic deficit and endpoint
scaling argument. -2.8ex -0.8ex -.2ex 1.45ex .2ex\*AI Reviewers
Independent mathematical and primary-source review checked the 1990
statement, Poisson/Green estimates, and entire-function limiting
argument.
