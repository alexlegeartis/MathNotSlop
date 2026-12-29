# Comparative convexity does not characterize the (p,k)-gamma function (2018)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Abstract

The logarithmic-mean and identric-mean convexity conditions proposed as alternatives to log-convexity in a characterization of the $(p,k)$-gamma function do not suffice. For $p=1$ and $k=2$, we construct positive smooth normalized solutions of its defining recurrence that satisfy both comparative convexity conditions on $(0,\infty)$ but differ from $\Gamma_{1,2}$. The construction uses a small periodic perturbation and a uniform stability estimate for the mean inequalities. Geometric-mean convexity, in contrast, does imply uniqueness for all admissible $p,k$, in accordance with earlier geometric-convexity uniqueness results.

## The question

For an integer $p\ge1$ and $k>0$, the $(p,k)$-gamma function is


$$
\Gamma_{p,k}(x)=
\frac{(p+1)!\,k^{p+1}(pk)^{x/k-1}}{\prod_{j=0}^p(x+jk)},\qquad x>0.
$$


It satisfies


$$
g(x+k)=\frac{pkx}{x+pk+k}g(x),\qquad g(k)=1.
\tag{R}
$$


For two means $M,N$, a continuous positive function $g$ is $MN$-convex if
$g(M(x,y))\le N(g(x),g(y))$ for all $x,y>0$.
Let $A,G,H,L,I$ denote the arithmetic, geometric, harmonic, logarithmic and identric means. In particular,


$$
L(x,y)=\frac{y-x}{\log y-\log x},\qquad
I(x,y)=\exp\left(\frac{y\log y-x\log x}{y-x}-1\right)
\quad(x\ne y),
$$


with both equal to $x$ on the diagonal. The classical mean inequalities are
$H\le G\le L\le I\le A$.

Song and Yin ([Open Problem 3.1, p. 4](https://www.ijopcm.org/Vol/2018/1.1.pdf#page=4)) ask whether a positive solution of (R) is necessarily $\Gamma_{p,k}$ if $g$ is $LL$-convex, $II$-convex, or $GG$-convex on the entire positive half-line. The log-convex characterization was known ([Nantomah 2017](https://doi.org/10.1501/Commua1_0000000807)).

### Theorem
For $p=1,k=2$, there exists a positive $C^\infty$ function $g\ne\Gamma_{1,2}$ satisfying (R) and both $LL$- and $II$-convexity on $(0,\infty)$. For every integer $p\ge1$ and $k>0$, a positive continuous $GG$-convex solution of (R) must instead equal $\Gamma_{p,k}$.


## Strict baseline inequalities

Set $c=(\log 2)/2$ and


$$
F(x)=\Gamma_{1,2}(x)=\frac{4e^{cx}}{x(x+2)},\qquad
\phi(x)=\log F(x).
$$


We have $F(2)=1$, $F(x+2)/F(x)=2x/(x+4)$, and
$\phi''(x)=x^{-2}+(x+2)^{-2}>0$. Thus $F$ is strictly log-convex and strictly convex.

The reciprocal composition $t\mapsto F(1/t)$ is also strictly convex. Indeed,


$$
\frac{F(1/t)}4=
\frac{t^2+ct}{1+2t}+
\sum_{n\ge2}\frac{c^n t^{2-n}}{n!(1+2t)}.
$$


The first term has second derivative $2(1-2c)/(1+2t)^3>0$. Each remaining summand is convex as the product of two nonnegative, nonincreasing convex functions: its second derivative is a sum of three nonnegative terms. The pointwise convergent sum is convex. In particular,


$$
F''(x)+2F'(x)/x\ge0.
\tag{1}
$$



For $x<y$, applying Jensen's inequality to $F$ and to its reciprocal composition, respectively, gives


$$
F(A(x,y)),\ F(L(x,y))\le
\frac{1}{y-x}\int_x^y F(t)\,dt.
$$


Here the average of $1/t$ over $[x,y]$ is $1/L(x,y)$.
Strict log-convexity makes the integral mean strictly smaller than
$\int_0^1 F(x)^{1-s}F(y)^s\,ds=L(F(x),F(y))$.
Consequently for $M=A,L$ the slack


$$
\Delta_M(x,y)=\log L(F(x),F(y))-\phi(M(x,y))
$$


is strictly positive for $x\ne y$.

A useful expression for the slack is


$$
\Delta_M(x,y)=\frac{\phi(x)+\phi(y)}2-\phi(M(x,y))
+J(\phi(y)-\phi(x)),\qquad
J(s)=\log\frac{\sinh(s/2)}{s/2},
\tag{2}
$$


with $J(0)=0$. From $J(s)=\log\int_{-1/2}^{1/2} e^{st}\,dt$, it follows that $J$ is even and smooth, strictly increasing for $s>0$, $|J'|\le1/2$, and $J(s)=s^2/24+O(s^4)$ near zero.

## Uniform stability of the slack

First, for every $\delta_0>0$ and $M=A,L$ we claim


$$
\inf_{\substack{0<x<y\\y-x\ge\delta_0}}\Delta_M(x,y)>0.
\tag{3}
$$


Since $\phi'(x)\to c>0$, choose $R>1$ with $\phi'(x)\ge c/2$ for $x\ge R$. For $x\ge R$, convexity and monotonicity of $\phi$ and $M\le A$ imply by (2)
$\Delta_M(x,y)\ge J(c(y-x)/2)\ge J(c\delta_0/2)>0$.

For $0<x\le R$ and $y\ge x+\delta_0$, strict positivity and continuity suffice on compact subsets. Consider an escaping sequence with $x\to0$ or $y\to\infty$. Put $W=\max(\phi(x),\phi(y))$, and let $b_0=\inf_{t>0}\phi(t)>-\infty$. Then $W\to\infty$. For any real $u,v$, the inequality $e^s\ge1+s$ for $s=|u-v|$ gives


$$
\log L(e^u,e^v)\ge\max(u,v)-\log(1+|u-v|).
$$


In particular $\log L(F(x),F(y))\ge W-\log(1+W-b_0)$.

Put $t=M(x,y)$, so $\sqrt{xy}\le t\le(x+y)/2$.
If $t\ge1$, then $\phi(t)\le C+c(y+R)/2$ for a fixed $C$.
When $y\to\infty$, $\phi(y)=cy-O(\log y)$, giving $\phi(t)\le W/2+o(W)$; if $y$ stays bounded, $\phi(t)$ is bounded above. If $t<1$, then


$$
\phi(t)\le C'-\log t\le C'-\tfrac12(\log x+\log y)
\le W/2+C'',
$$


using $y\ge\delta_0$, $x\le R$, and $\phi(x)\ge-\log x-\text{const}$ on this range. Thus the slack tends to $+\infty$ along every escaping sequence, also when both endpoints escape. This proves (3).

Next, for each fixed $a_0>0$ there are $d_0>0,\eta_0>0$ such that, for $M=A,L$,


$$
\Delta_M(x,x+\delta)\ge\eta_0\delta^2
\qquad(x\ge a_0,\ 0<\delta\le d_0).
\tag{4}
$$


For $x\ge R$, use $J(c\delta/2)/\delta^2\to c^2/96>0$.
For $a_0\le x\le R$, put $m=(x+y)/2$.
Taylor expansions uniform on a compact enlargement of this interval give


$$
L(x,y)=m-\frac{\delta^2}{12m}+O(\delta^4),
\quad
\frac{\phi(x)+\phi(y)}2=\phi(m)+\frac{\phi''(m)}8\delta^2+o(\delta^2),
$$


and $\phi(y)-\phi(x)=\phi'(m)\delta+o(\delta)$. Substituting in (2), the respective coefficients of $\delta^2$ for $M=A,L$ are


$$
\frac{3\phi''+\phi'^2}{24},\qquad
\frac{3\phi''+2\phi'/m+\phi'^2}{24},
$$


evaluated at $m$. The first is positive. By (1),
$\phi''+2\phi'/m+\phi'^2=(F''+2F'/m)/F\ge0$, so the second is at least $2\phi''/24>0$. These continuous coefficients have positive minima on the compact range. The uniform expansion proves (4).

## Periodic deformation

Choose a nonzero smooth $2$-periodic real function $\psi$ vanishing near each even integer, obtained by periodically extending a smooth bump supported in $(1/2,3/2)$. Define


$$
g_\varepsilon(x)=F(x)e^{\varepsilon\psi(x)}.
$$


For every $\varepsilon>0$, this function is positive, smooth, distinct from $F$, and satisfies (R) for $p=1,k=2$, including the normalization at 2. Denote the slack with $g_\varepsilon$ replacing $F$ by $\Delta_{M,\varepsilon}$.

Choose $a_0=1/8$ and $d_0\le1/8$ sufficiently small for (4). If $x<a_0$ and $y-x\le d_0$, then $x,y,M(x,y)<1/4$ and the perturbation vanishes at all three points. Thus the slack is unchanged.

For $x\ge a_0$ and $0<\delta=y-x\le d_0$, we show


$$
|\Delta_{M,\varepsilon}-\Delta_M|\le C_1\varepsilon\delta^2
\qquad(0<\varepsilon\le1).
\tag{5}
$$


By (2) the difference is


$$
\varepsilon\left[\frac{\psi(x)+\psi(y)}2-\psi(M(x,y))\right]
+J(s+\varepsilon r)-J(s),
\quad s=\phi(y)-\phi(x),\quad r=\psi(y)-\psi(x).
$$


The first term is bounded in modulus by


$$
\varepsilon\left(\frac{\|\psi''\|_\infty}{8}\delta^2+
\|\psi'\|_\infty|A-M|\right)
\le
\varepsilon\left(\frac{\|\psi''\|_\infty}{8}+
\frac{\|\psi'\|_\infty}{4a_0}\right)\delta^2,
$$


because $0\le A-L\le A-H=\delta^2/[2(x+y)]$.
On $x\ge a_0$, $\phi'$ is bounded, so $|s|\le C_2\delta$ and $|r|\le\|\psi'\|_\infty\delta$. Since $J'(0)=0$ and $J''$ is bounded on the relevant compact interval of arguments, the second term is bounded by $C_3\varepsilon\delta^2$. This proves (5).

For all $\delta\ge d_0$ the global bound $|J'|\le1/2$ gives


$$
|\Delta_{M,\varepsilon}-\Delta_M|\le3\varepsilon\|\psi\|_\infty.
$$


Taking $\varepsilon>0$ sufficiently small, (3) and (4)–(5) simultaneously preserve strict positivity of both slacks off the diagonal; near zero the slack was unchanged. Thus


$$
g_\varepsilon(L(x,y))<L(g_\varepsilon(x),g_\varepsilon(y)),
\quad
g_\varepsilon(A(x,y))<L(g_\varepsilon(x),g_\varepsilon(y))
\quad(x\ne y).
\tag{6}
$$



We may further decrease $\varepsilon$ so $g_\varepsilon$ is strictly convex. Indeed,


$$
\frac{g_\varepsilon''}{g_\varepsilon}
=(\phi'+\varepsilon\psi')^2+\phi''+\varepsilon\psi''
$$


differs uniformly by $O(\varepsilon)$ from the strictly positive function $\phi'^2+\phi''$ on $[a_0,\infty)$. The latter is bounded below by a positive constant because it tends to $c^2>0$ at infinity. On $(0,a_0)$ the function is unchanged. Convexity, $L\le I\le A$, and (6) imply


$$
g_\varepsilon(I(x,y))
\le\max\{g_\varepsilon(L(x,y)),g_\varepsilon(A(x,y))\}
\le L(g_\varepsilon(x),g_\varepsilon(y))
\le I(g_\varepsilon(x),g_\varepsilon(y)).
$$


This proves both requested negative answers.

## Geometric-mean convexity

Let now $p\ge1,k>0$ be arbitrary and $F=\Gamma_{p,k}$. Every positive continuous normalized solution of (R) has the form $g=Fq$, where $q$ is positive, continuous and $k$-periodic with $q(k)=1$. Write


$$
\phi(x)=\log F(x)=C+cx-\sum_{j=0}^p\log(x+jk),
\quad c=\frac{\log(pk)}{k}.
$$


Uniformly for $t$ in any compact positive interval,


$$
\phi(nk+t)=C_n+ct+o(1),\qquad
C_n=C+cnk-(p+1)\log(nk).
$$


If $g$ is $GG$-convex, apply its inequality at $nk+x,nk+y$. Write
$t_n=\sqrt{(nk+x)(nk+y)}-nk$; then $t_n>0$ and $t_n\to(x+y)/2$.
By periodicity of $q$, the logarithmic inequality becomes


$$
\phi(nk+t_n)+\log q(t_n)
\le\frac{\phi(nk+x)+\phi(nk+y)+\log q(x)+\log q(y)}2.
$$


Passing to the limit cancels $C_n$ and the affine terms, giving


$$
\log q((x+y)/2)\le\tfrac12(\log q(x)+\log q(y)).
$$


Continuity makes $\log q$ convex. A convex periodic function on a half-line is constant (its secant slopes over each period are zero, and monotonicity of secant slopes rules out any nonzero slope). Hence $q\equiv1$.

For completeness, differentiating $u\mapsto\log F(e^u)$, with $x=e^u$, gives


$$
\frac{d^2}{du^2}\log F(e^u)
=x\left[c-\sum_{j=1}^p\frac{jk}{(x+jk)^2}\right].
$$


The sum is decreasing from $H_p/k$, where $H_p=\sum_{j=1}^p 1/j$. Thus a $GG$-convex normalized solution exists exactly when $\log(pk)\ge H_p$.

## Related work

The comparative-convexity question is motivated by logarithmic and identric mean inequalities of Bhayo and Yin ([2014](https://doi.org/10.1515/ausm-2015-0002), [2015](https://doi.org/10.15393/j3.art.2015.2709)) for increasing log-convex functions; the baseline used here is not increasing near zero. The main contribution is the globally stable periodic deformation, which gives simultaneous $LL$ and $II$ counterexamples.

The positive geometric-mean clause belongs to older geometric-convexity uniqueness theory. Gronau and Matkowski ([1994](https://doi.org/10.1007/BF03323051)) show that a recurrence $h(t+1)=G(t)h(t)$ has at most one geometrically convex solution near infinity up to multiplication by a constant when $G$ is logarithmically concave near infinity and $G(t+\delta)/G(t)\to1$ for some $\delta>0$. Here rescaling $x=kt$ gives $G(t)=pkt/(t+p+1)$, satisfying both conditions. For $pk>1$, the explicit $F$ is eventually geometrically convex, so their theorem already implies uniqueness. The direct proof also covers parameter ranges with no globally $GG$-convex solution. Nantomah ([2017, Theorem 7](https://doi.org/10.1501/Commua1_0000000807)) studies the same geometric-convexity derivative for $e^x\Gamma_{p,k}(x)$. Matkowski ([2018](https://doi.org/10.5486/PMD.2018.8125)) studies a different complementary-mean product characterization for the classical Euler recurrence.

## AI Usage.

OpenAI Dot carried out the mathematical investigation, including the periodic deformation and its uniform stability proof.

## AI Reviewers.

A separate OpenAI Dot research agent independently checked the original problem, the proof and relevant literature. No formal proof-assistant verification is claimed.

## References

1. Zhi-Min Song and Li Yin. *[A new Bohr-Mollerup type theorem related to gamma function with two parameters](https://www.ijopcm.org/Vol/2018/1.1.pdf#page=4)*. International Journal of Open Problems in Computer Science and Mathematics 11(1) (2018), 1–5, Open Problem 3.1.
2. Kwara Nantomah. Convexity properties and inequalities concerning the $(p,k)$-gamma function. Communications Faculty of Sciences University of Ankara Series A1 Mathematics and Statistics 66(2) (2017), 130–140. [doi:10.1501/Commua1_0000000807](https://doi.org/10.1501/Commua1_0000000807).
3. Barkat Ali Bhayo and Li Yin. Logarithmic mean inequality for generalized trigonometric and hyperbolic functions. Acta Universitatis Sapientiae, Mathematica 6(2) (2014), 135–145. [doi:10.1515/ausm-2015-0002](https://doi.org/10.1515/ausm-2015-0002), [arXiv:1404.6732](https://arxiv.org/abs/1404.6732).
4. Barkat Ali Bhayo and Li Yin. On the generalized convexity and concavity. Problems of Analysis—Issues of Analysis 4(22)(1) (2015), 3–10. [doi:10.15393/j3.art.2015.2709](https://doi.org/10.15393/j3.art.2015.2709).
5. Detlef Gronau and Janusz Matkowski. Geometrically convex solutions of certain difference equations and generalized Bohr-Mollerup type theorems. Results in Mathematics 26 (1994), 290–297. [doi:10.1007/BF03323051](https://doi.org/10.1007/BF03323051).
6. Janusz Matkowski. Characterization of the Euler gamma function with the aid of an arbitrary mean. Publicationes Mathematicae Debrecen 93 (2018), 163–170. [doi:10.5486/PMD.2018.8125](https://doi.org/10.5486/PMD.2018.8125).
