# The density question

For a symmetric function $f:D\times D\to\mathbb R$ on a convex set $D$, Burai and Makó [Burai and Makó, 2016, Section 2, p. 308](https://doi.org/10.5486/PMD.2016.7663) call $f$ $t$-Schur-convex if 

$$
f(tx+(1-t)y,(1-t)x+ty)\le f(x,y)
$$

 for all $x,y\in D$. They ask whether one nontrivial weight $t\in(0,1)$ forces this inequality for a dense set of weights, as in the usual Wright-convex setting. Kiss [Kiss, 2019, p. 9](https://dea.lib.unideb.hu/server/api/core/bitstreams/2c8ecaa6-fdd6-43a8-b43f-52c7c53c6407/content#page=21) restates the density question in his 2019 thesis. We answer it and characterize every possible parameter set.

With $q=|2t-1|$, define $T_q(x,y)=((1+q)x/2+(1-q)y/2,(1-q)x/2+(1+q)y/2)$ and let 

$$
M_f=\{q\in[0,1]:f(T_q(x,y))\le f(x,y)\ \text{for all }x,y\in D\}.
$$

 Symmetry means that the original set of weights is exactly the inverse image of $M_f$ under $t\mapsto|2t-1|$.

**Theorem 1**. The sets $M_f$ attainable by real-valued symmetric functions on $\mathbb R^2$ are exactly the multiplicative submonoids of $[0,1]$ containing $1$. Every such set can be attained by a bounded function. For lower-semicontinuous, continuous or $C^\infty$ symmetric functions, the attainable sets are exactly the closed multiplicative submonoids containing $1$; they too can be attained by bounded functions.

# Arbitrary and continuous realizations

The identity $T_1=I$ shows that $1\in M_f$. The matrix identity $T_qT_r=T_{qr}$ implies closure under products. This is the contraction-coordinate version of the composition property established in the original work. For a lower-semicontinuous $f$, the set $M_f$ is closed: if $q_n\in M_f$ tends to $q$, then $T_{q_n}(x,y)\to T_q(x,y)$ for each pair and lower semicontinuity passes the defining inequality to the limit.

Conversely, fix any multiplicative submonoid $M\subset[0,1]$ containing $1$. Define the bounded symmetric function 

$$
f(x,y)=\mathbf1_{\{|x-y|\notin M\}}.
$$

 The operation $T_q$ multiplies the absolute difference by $q$. If $q\in M$, it preserves the zero set of $f$, so $f(T_q(x,y))\le f(x,y)$. If $q\notin M$, test a pair with $|x-y|=1$: the original value is zero and the contracted value is one. Hence $M_f=M$.

For a closed monoid $M$ let $h(r)=\operatorname{dist}(r,M)$ for $r\ge0$. If $q\in M$, the inclusion $qM\subset M$ gives $h(qr)\le qh(r)\le h(r)$. Taking $f(x,y)=\min\{1,h(|x-y|)\}$ gives a bounded Lipschitz realization, again testing $|x-y|=1$ to exclude every $q\notin M$.

In particular, for any $a\in(0,1)$ the closed monoid 

$$
M=\{0\}\cup\{a^j:j=0,1,2,\ldots\}
$$

 contains a nontrivial contraction but is not dense. The example answers the original question negatively for every fixed $t\in(0,1)$ with $t\ne 1/2$, taking $a=|2t-1|$. For $t=1/2$ use $M=\{0,1\}$. This already disproves density even with a Lipschitz function.

# Smooth realizations

If $M=\{1\}$, let $f(x,y)=1-\exp(-( (x-y)^2-1)^2)$. It is bounded, nonnegative, smooth and vanishes at difference of magnitude one, excluding all $q<1$. Every other closed monoid contains zero (powers of any positive element below one converge to zero). Put 

$$
S=\{-\log q:q\in M\setminus\{0\}\}\subset[0,\infty).
$$

 It is a closed additive monoid containing zero. For $u\in\mathbb R$ set $h(u)=\operatorname{dist}(u,S)$. Since $S+s\subset S$ for $s\in S$, one has $h(u+s)\le h(u)$.

For $\varepsilon>0$, choose a nonnegative smooth mollifier $\eta_\varepsilon$ of integral one supported in $[-\varepsilon,\varepsilon]$. The convolution $h_\varepsilon=h*\eta_\varepsilon$ is well defined, nonnegative, and satisfies 

$$
h_\varepsilon(u+s)\le h_\varepsilon(u),\qquad
|h_\varepsilon(u)-h(u)|\le\varepsilon .
$$

 Here the second inequality uses the $1$-Lipschitz property of distance. In particular $h_\varepsilon(u)\le\varepsilon$ on $S$. Define a smooth bounded nondecreasing function 

$$
\chi_\varepsilon(t)=
\begin{cases}
0,&t\le\varepsilon,\\
\exp(-1/(t-\varepsilon)),&t>\varepsilon.
\end{cases}
$$

 Then $g_\varepsilon=\chi_\varepsilon\circ h_\varepsilon$ is bounded, nonnegative, vanishes on $S$, and is nonincreasing under translation by any $s\in S$. Each of its derivatives is bounded: the positive-order derivatives of the convolution are bounded by the Lipschitz constant of $h$ times appropriate mollifier derivative integrals (subtract $h(u)$ inside the integrals), and every derivative of $\chi_\varepsilon$ is bounded.

Let $\varepsilon_j=2^{-j}$ and choose $c_j>0$ small enough that $c_j\|g_{\varepsilon_j}^{(r)}\|_\infty\le2^{-j}$ for every $0\le r\le j$, and $c_j\le2^{-j}$. The series $g=\sum_{j\ge1}c_jg_{\varepsilon_j}$ converges uniformly with all derivatives, giving a bounded smooth function with bounded derivatives. It is still translation-monotone under $S$ and vanishes exactly on $S$: for $u\notin S$, the distance $h(u)>0$ implies $h_{\varepsilon_j}(u)>\varepsilon_j$ for large $j$, so some summand is positive.

Now define 

$$
\psi(r)=e^{-1/r}g(-\log r)\quad(r>0), \qquad \psi(0)=0.
$$

 The function is flat at zero, since all its derivatives are bounded near zero by an exponential times a polynomial in $1/r$. Its even extension is bounded and smooth on $\mathbb R$. For $q\in M$ positive, $-\log q\in S$ and $0<q\le1$, so $g(-\log(qr))\le g(-\log r)$ and $e^{-1/(qr)}\le e^{-1/r}$. Hence $\psi(qr)\le\psi(r)$; this also holds for $q=0$. Since $\psi(1)=0$ and $\psi(q)>0$ for every $q\notin M$ in $[0,1]$, the bounded smooth function $f(x,y)=\psi(|x-y|)$ has exactly $M_f=M$.

# Related work and scope

The original composition property in [Burai and Makó, 2016](https://doi.org/10.5486/PMD.2016.7663) and the density result for ordinary Wright-convex functions are prior. The later theory of matrix-valued Schur-convexity [Olbryś and Szostok, 2020](https://doi.org/10.1007/s00025-020-1154-0) extends the matrix formulation. Our conclusion concerns arbitrary symmetric bivariate functions, not the more restrictive separable form $f(x,y)=g(x)+g(y)$ of Wright-convexity. It resolves the original density question and gives the exact possible contraction sets even with smoothness. The 2019 thesis [Kiss, 2019](https://dea.lib.unideb.hu/server/api/core/bitstreams/2c8ecaa6-fdd6-43a8-b43f-52c7c53c6407/content) is a restatement of the same question, not a second result. A targeted screen did not identify this exact realization theorem; exhaustive priority is not claimed.

# AI Usage

OpenAI Dot developed the monoid and smooth realization constructions and inspected the original question and related literature.

# AI Reviewers

An independent OpenAI Dot review checked the source question, contraction composition, zero-set construction, and the smooth mollification and flat extension. No external peer review or formal kernel verification is claimed.
