# Original questions

Keady and Wiwatanapataphee ask:

> Is the inverse of $\phi_2$ completely monotone? Is the inverse of $\phi_1$ completely monotone (and, perhaps even Stieltjes)? *Keady and Wiwatanapataphee, Question 1, p. 3. (Keady and Wiwatanapataphee 2017)*

Here $\phi_1(u)=\arctan(1/u)/u$ and $\phi_2(u)=\phi_1(\sqrt u)$. Thus their inverses are respectively $\mu$ and $\mu^2$. The journal paper asks about complete monotonicity under dilation of a rectangle for positive Robin parameter (Keady and Wiwatanapataphee 2018, sec. 6). The inverse $\phi_2^{-1}$ is also explicitly asked about in (Keady, Khajohnsaksumeth, and Wiwatanapataphee 2018). Strict complete monotonicity means $(-1)^k f^{(k)}(w)>0$ for every $w>0$ and every integer $k\ge0$.

# A positive Laplace density

Let $a=\pi/2$, $F(z)=z\tan z$, $m(z)=\cot z$. For each $w>0$, there is a unique $x_w\in(0,a)$ with $F(x_w)=w$, as the real function increases from zero to infinity. On positive arguments $\phi_1(m(x))=F(x)$, so $\mu(w)=m(x_w)$. We show that the negative derivative has a strictly positive Laplace density.

Work on the positively oriented rectangle $[0,a]\times[-R,R]$ in the complex $z$-plane with the integrand $m(z)F'(z)/(F(z)-w)^2$. The apparent boundary singularities at $z=0,a$ are removable: at $0$, $m(z)=1/z+O(z)$ and $F'(z)=2z+O(z^3)$; at $a$, $m(z)=O(z-a)$, $F'(z)=O((z-a)^{-2})$, and $(F(z)-w)^{-2}=O((z-a)^2)$. One may equivalently indent both by semicircles of radius $\varepsilon$, whose integrals vanish. For $z=x+iy$ with $0<x<a$, $$\operatorname{Im}F(z)=\frac{x\sinh(2y)+y\sin(2x)}{\cos(2x)+\cosh(2y)}$$ has the sign of $y$ when $y\ne0$, so the only pole inside is $z=x_w$. Its residue is $\mu'(w)$, by using the local coordinate $F(z)$ (its derivative is strictly positive at $x_w$). The top and bottom integrals vanish as $R\to\infty$, because $F(z)=\pm iz+O(R e^{-2R})$, $F'$ and $m$ stay bounded there and $|F-w|\gg R$ uniformly on $0\le\operatorname{Re}z\le a$.

On the upper left side $z=iy$, $F(z)=-r$, where $r=y\tanh y$ increases bijectively from $0$ to $\infty$, and $m(z)=-i\coth y$. Traversal of the upper left side is downward, and the lower side is conjugate with opposite orientation. Dividing their combined contribution by $2\pi i$ therefore gives $$-\frac1\pi\int_0^\infty \frac{\coth y(r)}{(w+r)^2}\,dr .$$ At $r\downarrow0$, $\coth y(r)=O(r^{-1/2})$; at infinity it is bounded.

On the upper right side $z=a+iy$, $F(z)=-y\coth y+i a\coth y$, $m(z)=-i\tanh y$; the side is traversed upward. Integrating $m\,dF/(F-w)^2$ by parts gives $\int dm/(F-w)$, since $m/(F-w)\to0$ at both endpoints: at $0$, $m=O(y)$, $F=O(y^{-1})$ with modulus comparable to $y^{-1}$, and at infinity $F\sim-y+ia$. Now $dm=-i\operatorname{sech}^2 y\,dy$. The lower side is conjugate with opposite orientation, so the combined right contribution divided by $2\pi i$ is $$\frac1\pi\operatorname{Re}\int_0^\infty \frac{\operatorname{sech}^2 y}{w+y\coth y-i a\coth y}\,dy .$$ Together the two vertical contributions equal $\mu'(w)$.

Insert $1/(w+r)^2=\int_0^\infty t e^{-t(w+r)}dt$ on the left and the ordinary Laplace identity $1/u=\int_0^\infty e^{-ut}dt$ for the right complex denominator (its real part is at least $w+1$). The left interchange is Tonelli and finite by the displayed endpoint estimates. The right interchange is absolute by $\int_0^\infty\operatorname{sech}^2 y\,dy=1$ and $\operatorname{Re}u\ge w+1$. This yields $$-\mu'(w)=\int_0^\infty e^{-wt}D(t)\,dt.$$ $$\begin{aligned}
 D(t)&=\frac{t}{\pi}\int_0^\infty e^{-tr}\coth y(r)\,dr
 \\ &\quad-\frac1\pi\int_0^\infty \operatorname{sech}^2 y\,e^{-ty\coth y}\cos(at\coth y)\,dy.\end{aligned}$$ The first integral term is at least $1/\pi$, since $\coth y(r)\ge1$. The second has absolute value at most $e^{-t}/\pi$, since $y\coth y\ge1$. Thus $D(t)\ge(1-e^{-t})/\pi>0$ for every $t>0$. At every $w>0$, finiteness of the transform at $w/2$ allows multiplication by each $t^k$ under $e^{-wt}$, giving every strict alternating derivative of $-\mu'$, and hence of $\mu$ from first order onwards. Also $\mu(w)\to0$ as $w\to\infty$; integration with Tonelli gives $\mu(w)=\int_0^\infty e^{-wt}D(t)/t\,dt$ if desired. No boundary inversion or unexplained branch outside this strip is used.

# The Stieltjes question

The identity $(w+1)\mu=a+\mu-\arctan\mu$ follows from the definition, with $a=\pi/2$. Since $\mu\le a/w$ and $0<\mu-\arctan\mu=O(\mu^3)$, it gives $$\mu(w)=\frac a{w+1}+O(w^{-4})
   =\frac a w-\frac a{w^2}+\frac a{w^3}+O(w^{-4}),
  \qquad \mu(w)>\frac a{w+1}.$$ Suppose $\mu(w)=\int_{[0,\infty)}(w+r)^{-1}\,d\nu(r)$ with $\nu$ positive; the constant term of any Stieltjes representation must vanish since $\mu(\infty)=0$, and any $1/w$ term is included as mass at zero. Monotone convergence in $w\mu(w)$ gives $\int d\nu=a$. In $w^2(a/w-\mu(w))$ it gives $\int r\,d\nu=a$, since the integrand is $wr/(w+r)$. In $w^3(\mu(w)-a/w+a/w^2)$ it gives $\int r^2\,d\nu=a$, using the integrand $wr^2/(w+r)$. Hence $\int(r-1)^2\,d\nu=0$, forcing $\mu(w)=a/(w+1)$, a contradiction. This concerns the inverse $\mu$, not the already understood Stieltjes properties of the direct functions.

# Robin dilation on boxes

The inverse $\mu^2$ of $\phi_2$ is strictly completely monotone by Leibniz’s rule. For $\Omega=\prod_{j=1}^N(-a_j,a_j)$ and the article’s convention $u+\beta\partial_nu=0$ with fixed $\beta>0$, the lowest interval mode on $(-ta_j,ta_j)$ has frequency $v_j$ determined by $v_j\tan(ta_jv_j)=1/\beta$ with $0<ta_jv_j<\pi/2$. Thus $\beta v_j=\mu(ta_j/\beta)$, and separation of variables gives $$\lambda_1(t\Omega;\beta)=\beta^{-2}\sum_{j=1}^N\mu(ta_j/\beta)^2
 \qquad(t>0).$$ Positive rescaling of the argument and finite sums preserve strict complete monotonicity. This answers the dilation question for all boxes, not arbitrary domains.

# Related Work

The original preprint established several convexity properties and gave a Burniston–Siewert representation for the root of the tangent equation; it also suggested local inverse-residue and Pick-function approaches (Keady and Wiwatanapataphee 2017, 33–35). The present proof uses a full-strip residue for the derivative and bounds its two boundary densities directly. They also showed that the inverse of the Stieltjes function $\phi_2$ is not itself Stieltjes (Keady and Wiwatanapataphee 2017, Corollary 1). The residue argument above proves all derivative signs and separates $\mu$ itself from the Stieltjes class. No conclusion about inverses of arbitrary completely monotone functions is intended.

# AI Usage

OpenAI Dot developed the rectangle residue formula for the first derivative, converted both vertical boundary contributions into Laplace integrals, and proved positivity by direct domination. No computational proof or proof assistant was used.

# AI Reviewers

A separate OpenAI Dot reviewer independently checked the original questions, the contour orientation and analytic limits, and the Robin normalization. This reviewer also supplied the resolvent moment argument separating $\mu$ from the Stieltjes class.





Keady, Grant, N. Khajohnsaksumeth, and Benchawan Wiwatanapataphee. 2018. “On Functions and Inverses, Both Positive, Decreasing and Convex: And Stieltjes Functions.” *Cogent Mathematics & Statistics* 5: 1477543. <https://doi.org/10.1080/25742558.2018.1477543>.





Keady, Grant, and Benchawan Wiwatanapataphee. 2017. “Inequalities for the Fundamental Robin Eigenvalue of the Laplacian for Box-Shaped Domains.” <https://arxiv.org/abs/1705.09147>.





———. 2018. “Inequalities for the Fundamental Robin Eigenvalue for the Laplacian on N-Dimensional Rectangular Parallelepipeds.” *Mathematical Inequalities & Applications* 21 (4): 911–30. <https://doi.org/10.7153/mia-2018-21-62>.




