# The question

In [@csordas Open Problem 4.12], Csordas asks for a characterization of
admissible kernels with all Fourier-transform zeros in
$S(1)=\{z:|\operatorname{Im}z|\le1\}$. Here an admissible kernel is
smooth, even, positive, strictly decreasing on the positive half-line,
and every derivative satisfies the super-Gaussian decay in Definition
1.2 of the source. We use the full Fourier transform
$F(z)=\int_{\mathbb R}K(t)e^{izt}\,dt$; the factor two relative to (1.1)
has no effect on the zeros.

::: theorem
**Theorem 1**. *For any $b\ge0$, define
$$A_{b,m}(t)=\int_{\mathbb R}(2s)^m e^{2bs}K(s+t)K(s-t)\,ds,
 \qquad m=0,1,2,\ldots.$$ Then all zeros of $F$ belong to $S(b)$ if and
only if every $A_{b,m}$ is positive definite on $\mathbb R$.
Equivalently, $A_{y,1}$ is positive definite for every rational $y>b$.*
:::

# Proof

For fixed real $x$, define the entire function
$$G_x(v)=F(x+i(b+v))F(x-i(b+v)).$$ On the real axis it equals
$|F(x+i(b+v))|^2$ because $F$ is real entire. In the product integral,
substitute the sum and difference of the two integration variables and
use the evenness of $K$. The result is
$$G_x(v)=2\int_{\mathbb R} e^{2ixt}
 \int_{\mathbb R} e^{2(b+v)s}K(s+t)K(s-t)\,ds\,dt.$$ The decay
assumption justifies all derivatives by dominated convergence on compact
sets of complex $v$. Moreover each $A_{b,m}$ is Schwartz, by
differentiating under the integral and using
$|s+t|^r+|s-t|^r\ge c_r(|s|^r+|t|^r)$ for $r=2+\varepsilon>2$. It is
real and even in $t$. Thus
$$G_x^{(m)}(0)=2\int_{\mathbb R} e^{2ixt} A_{b,m}(t)\,dt.$$ By Bochner's
theorem and Fourier inversion this derivative is nonnegative for all
real $x$ exactly when $A_{b,m}$ is positive definite.

Suppose first that all zeros of $F$ lie in $S(b)$. By the growth bound
following Definition 1.2 in [@csordas], $F$ is entire of order strictly
smaller than two. Since it is even and $F(0)>0$, Hadamard factorization
in opposite-root pairs gives
$$F(z)=F(0)\prod_{\{\rho,-\rho\}}\left(1-\frac{z^2}{\rho^2}\right),
 \qquad\sum|\rho|^{-2}<\infty,$$ with multiplicity. The paired factors
cancel the linear genus-one exponentials and evenness removes the
remaining linear exponential. At $z=x+i(b+v)$ each factor in the squared
modulus has, for real $v$, the expression
$$\frac{[(x-\operatorname{Re}\rho)^2+(b-\operatorname{Im}\rho+v)^2]
 [(x+\operatorname{Re}\rho)^2+(b+\operatorname{Im}\rho+v)^2]}{|\rho|^4}.$$
All its coefficients as a polynomial in $v$ are nonnegative because
$b\pm\operatorname{Im}\rho\ge0$. Finite paired products therefore have
nonnegative coefficients. Their corresponding entire products with
conjugate factors converge locally uniformly, hence the Taylor
coefficients of $G_x$ are also nonnegative.

Conversely, if all the kernels are positive definite, every Taylor
coefficient of $G_x$ is nonnegative. If $G_x(v_0)=0$ for a real $v_0>0$,
all coefficients must be zero, making the entire product identically
zero. This is impossible since $F(0)>0$. Thus $F$ has no zero with
imaginary part greater than $b$, and reality excludes the lower
half-plane outside the strip.

Finally the derivative with respect to the imaginary coordinate at any
height $y$ equals twice the Fourier transform of $A_{y,1}$. Necessity
follows from the same product argument with boundary $y>b$. If the
rational-height kernels are positive definite, continuity of the
derivative gives nonnegative derivative for all real $y>b$. A zero there
would force the nonnegative squared modulus to vanish throughout an
interval to its left above $b$, contradicting analyticity. This proves
the equivalent family. $\square$

# Scope and related work

At $b=0$ the odd kernels vanish and the even family recovers Csordas's
Theorem 3.7 up to scaling. The new criterion holds at positive
boundaries without additional logarithmic concavity. Sondow and
Dumitrescu [@sondow] discuss monotonicity of the squared modulus in
zero-free half-planes for the Riemann xi-function. We give a kernel-side
countable criterion for the full class in Problem 4.12; it is not a
finite test or a proof of the Riemann hypothesis.
