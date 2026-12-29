# Sharpness and nonattainment in the fourth-moment Heisenberg–Weyl inequality (2005)

Alexey Kravatskiy

Research led by OpenAI Dot.

## Historical question and theorem

[Rassias (2004), §8.1, pp. 26–29](https://ftp.icm.edu.pl/packages/EMIS/journals/JIPAM/images/025_03_JIPAM/025_03.pdf#page=26) established the fourth-moment inequality (H2) and gave formal negative-sign equality solutions in terms of Bessel functions. In [Rassias (2005), Queries, p. 6](https://ftp.icm.edu.pl/packages/EMIS/journals/JIPAM/images/169_04_JIPAM/169_04.pdf#page=6) and [the second 2005 paper, Problem 1, p. 10](https://emis.de/ft/20425#page=10), he asked for a limiting argument and why the formal equality is not attained in $L^2(\mathbb R)$; the limiting request is repeated in [Rassias (2006), p. 3](https://emis.de/ft/14124#page=3).

Use the Fourier convention $\widehat f(\xi)=\int_{\mathbb R}e^{-2\pi ix\xi}f(x)\,dx$, extended by Plancherel. Fix arbitrary real centers $x_m,\xi_m$. For nonzero $f\in L^2(\mathbb R)$ with finite fourth moments


$$
X_4(f)=\int_{\mathbb R}(x-x_m)^4|f(x)|^2\,dx,\qquad
P_4(f)=\int_{\mathbb R}(\xi-\xi_m)^4|\widehat f(\xi)|^2\,d\xi ,
$$


Rassias's original inequality [H2, pp. 2–3](https://emis.de/ft/20425#page=2) states


$$
X_4(f)P_4(f)\ge \frac{E(f)^2}{64\pi^4},
$$


where $b=2\pi\xi_m$, $d=x-x_m$, and


$$
E(f)=2\int_{\mathbb R}
\big((1-b^2d^2)|f|^2-d^2|f'|^2-2bd^2\operatorname{Im}(f\overline{f'})\big)\,dx.
$$


We prove this inequality is strict on the entire nonzero finite-fourth-moment domain, while


$$
\sup_{\substack{0\ne f\in L^2(\mathbb R)\\X_4(f),P_4(f)<\infty}}
\frac{E(f)^2}{64\pi^4 X_4(f)P_4(f)}=1 .
$$


The sharp sequence consists of smooth compactly supported cutoffs of the formal equality solution, and can be normalized with exact means $x_m,\xi_m$. This is sharpness of a function-dependent right-hand side, not a universal constant for the moment product.

## 1. Reduction and full-domain integration by parts

Define


$$
g(t)=e^{-ib(t+x_m)}f(t+x_m).
$$


Translation, modulation and Plancherel give


$$
X_4(f)=\|t^2g\|_2^2,\qquad P_4(f)=(2\pi)^{-4}\|g''\|_2^2.
$$


The assumptions imply $g\in H^2(\mathbb R)$, $t^2g\in L^2$ and $tg\in L^2$. The derivatives here can be interpreted weakly.

To justify integration by parts, fix smooth $0\le \eta\le1$ supported on a bounded interval and equal to one on $[-1,1]$. Set $w_R(t)=t^2\eta(t/R)$. Then


$$
\operatorname{Re}\int w_R\overline g\,g''
=-\int w_R |g'|^2+\tfrac12\int w_R''|g|^2.
$$


The left-hand side is bounded in absolute value by $\|t^2g\|_2\|g''\|_2$, and $w_R''$ is uniformly bounded because it is a linear combination of $\eta(t/R)$, $(t/R)\eta'(t/R)$, $(t/R)^2\eta''(t/R)$. Fatou's lemma gives $tg'\in L^2$. Dominated convergence on all three terms yields


$$
\operatorname{Re}\langle t^2g,g''\rangle
=\|g\|_2^2-\|tg'\|_2^2,
$$


where $\langle u,v\rangle=\int\bar u v$. The identity


$$
|f'-ibf|^2=|f'|^2+b^2|f|^2+2b\operatorname{Im}(f\overline{f'})
$$


therefore gives $E(f)=2\operatorname{Re}\langle t^2g,g''\rangle$. All terms are integrable since $df,df'\in L^2$.

Rassias's inequality is exactly Cauchy–Schwarz for the real inner product $\operatorname{Re}\langle\cdot,\cdot\rangle$:


$$
\big(\operatorname{Re}\langle t^2g,g''\rangle\big)^2
\le \|t^2g\|_2^2\|g''\|_2^2.
$$


Both factors on the right are nonzero if $g\ne0$; otherwise $g$ would vanish off one point, or be affine in $L^2$.

## 2. Equality cannot occur

Equality in the real Hilbert-space inequality requires $g''=c\,t^2g$ with $c\in\mathbb R\setminus\{0\}$, including both signs.

For $c>0$, integrating against $\bar g$ gives $-\|g'\|_2^2=c\|tg\|_2^2$, impossible for nonzero $g$.

For $c=-a^2<0$, the weak ODE $g''+a^2t^2g=0$ is classical by local $H^2$ regularity and the equation. For $t>0$ consider


$$
W(t)=|g'(t)|^2+a^2 t^2|g(t)|^2.
$$


Differentiation gives $W'(t)=2a^2 t|g(t)|^2\ge0$. But $W$ is integrable on $(0,\infty)$ since $g',tg\in L^2$. A nonnegative increasing integrable function on this half-line must vanish identically. Hence $g=0$ there and everywhere by unique continuation for the ODE (equivalently, uniqueness of the initial-value problem). This excludes every nonzero finite equality function.

## 3. Formal equality solutions and a sharp sequence

Let $y$ be the real even solution of $y''+t^2y=0$ with $y(0)=1,\ y'(0)=0$. This smooth solution is the even $J_{-1/4}$ branch of Rassias's formal Bessel-function solution up to normalization; its power series for these initial values is given in the 2004 paper, p. 29.

For $t>0$, put $s=t^2/2$, $y(t)=t^{-1/2}u(s)$. Then


$$
y'=-\tfrac12 t^{-3/2}u+t^{1/2}u_s,\qquad
y''=\tfrac34 t^{-5/2}u+t^{3/2}u_{ss},
$$


so


$$
u_{ss}+\big(1+3/(16s^2)\big)u=0.
$$


Let $z=(u,u_s)^{\mathsf T}$, and write


$$
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},
\quad R(s)=\begin{pmatrix}0&0\\-3/(16s^2)&0\end{pmatrix}.
$$


Then $z'=(J+R(s))z$. For $v=e^{-sJ}z$, the rotated equation is


$$
v'=M(s)v,\qquad M(s)=e^{-sJ}R(s)e^{sJ},\qquad \|M(s)\|\le3/(16s^2)
$$


in Euclidean matrix norm. Because $v\ne0$ by ODE uniqueness, integrating $\lvert(d/ds)\log|v|\rvert\le\|M(s)\|$ on $s\ge1$ yields upper and strictly positive lower norm bounds. Its derivative is integrable and the tail integral is $O(1/s)$, so $v(s)\to v_\infty=(A,B)^{\mathsf T}\ne0$ with error $O(1/s)$. Rotating back gives


$$
y(t)=t^{-1/2}\big(A\cos(t^2/2)+B\sin(t^2/2)+O(t^{-2})\big),
\qquad |y'(t)|=O(t^{1/2}).
$$


Expanding the square shows


$$
\int_{R/2}^{R} t^4 y(t)^2\,dt
=\frac{A^2+B^2}{2}\int_{R/2}^{R}t^3\,dt+O(R^2).
$$


Indeed the oscillatory terms $\int t^3\cos(t^2)dt,\ \int t^3\sin(t^2)dt$ are $O(R^2)$ on that interval by substitution $s=t^2$ and integration by parts; the asymptotic error also contributes $O(R^2)$. The main term is strictly positive and of order $R^4$.

Choose $\chi$ even, smooth, compactly supported on $[-2,2]$, and identically one on $[-1,1]$; put $g_R(t)=\chi(t/R)y(t)$. These smooth compactly supported functions agree with $y$ on every fixed compact interval for sufficiently large $R$. Write $a_R=t^2g_R$ and $b_R=g_R''$. The preceding estimate gives $\|a_R\|_2\ge c_0R^2$. By the equation for $y$,


$$
b_R+a_R=\frac{2}{R}\chi'(t/R)y'(t)+\frac{1}{R^2}\chi''(t/R)y(t).
$$


On the derivative-support annulus $R\le |t|\le2R$, the $L^2$ norms of $y'$ and $y$ are $O(R)$ and $O(1)$, respectively. Hence $\|b_R+a_R\|_2=O(1)$. It follows that $\|b_R\|_2/\|a_R\|_2\to1$, and


$$
\frac{\operatorname{Re}\langle a_R,b_R\rangle}{\|a_R\|_2^2}
=-1+O(R^{-2}).
$$


Therefore


$$
\frac{\big(\operatorname{Re}\langle t^2g_R,g_R''\rangle\big)^2}
{\|t^2g_R\|_2^2\|g_R''\|_2^2}\longrightarrow1.
$$


In fact the deficit is $O(R^{-4})$: project $b_R$ onto $a_R$ in the real Hilbert space, and bound its perpendicular component by $\|b_R+a_R\|_2$.

Take $f_R(x)=e^{ibx}g_R(x-x_m)$ and use the exact reduction in Section 1. The constructed functions approach the requested sharp equality ratio. Since $g_R$ is real and even, its position and Fourier densities are even; their normalized means after the shift and modulation are precisely $x_m,\xi_m$. Dividing by $\|f_R\|_2$ does not change the ratio. This proves sharpness and hence supplies the requested limiting argument, without a nonzero extremizer in $L^2$.

## Attribution and scope

The original inequality, negative-sign formal equality ODE and its Bessel and power-series solutions are due to Rassias (2004). The present proof supplies the explicit smooth limiting construction and justifies nonattainment for both signs of the real equality equation. In the 2005 and 2006 sources, the question about nonnegativity of the integrand in $E(f)$, and the separate special-functions-only extremum principle (R), are different questions not addressed by this note. The repeated H2 questions count as one historical residual, not a new inequality.

## AI Reviewers

The note was independently reviewed.
