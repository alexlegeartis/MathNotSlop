# Question

Daróczy’s equation is $$f(x)=f(x+1)+f(x(x+1)),\quad x>0.$$ It has the standard solutions $c/x$. In their survey (Baron and Jarczyk 2001, sec. 6, p. 22), Baron and Jarczyk ask about

> *the uniqueness problem for the Daróczy equation in the class of regularly varying functions in the sense of Karamata.*

Recall that a positive regularly varying function of index $\rho$ satisfies $f(cx)/f(x)\to c^\rho$ for each fixed $c>0$.



**Theorem 1**. *For every positive continuous $1$-periodic function $\psi$, there exists a positive continuous solution to Daróczy’s equation with $$x f(x)=\psi(\log_2\log x)+o(1)\qquad(x\to\infty).$$ In particular a nonconstant $\psi$ gives a nonreciprocal solution, regularly varying with index $-1$. Conversely every positive regularly varying solution has index $-1$; its slowly varying factor $L(x)=xf(x)$ satisfies $L(x^2)/L(x)\to1$.*



# A harmonic construction

At state $x>0$, take a standard exponential random variable $E$ and put $N=\lfloor x(e^E-1)\rfloor$. For nonnegative integers $n$, $$\mathbb P_x(N\ge n)=\frac{x}{x+n},\qquad
 \mathbb P_x(N=n)=\frac{x}{(x+n)(x+n+1)}.$$ Move to $X'=(x+N)(x+N+1)$, and let $X_0=x,X_1,X_2,\ldots$ be the resulting Markov chain with independent exponentials $E_0,E_1,\ldots$.

The minimal transition $x\mapsto x(x+1)>x$ ensures that the chain reaches $X_k\ge2$ by a deterministic finite time depending only on any positive lower bound for its starting point. Write $Y_k=\log X_k$. Once $X_k\ge2$ we have $Y_{k+1}\ge2Y_k$. Setting $z=X_k+N_k$, $v=X_ke^{E_k}$, we have $z\le v<z+1$, and hence $$Y_{k+1}=2Y_k+2E_k+e_k,\qquad
 |e_k|\le\log(1+1/z)\le1/X_k.$$ Consequently the normalized logarithms converge almost surely: $$W_x=\lim_{k\to\infty}2^{-k}Y_k>0 .$$ Indeed the error and exponential series with geometric weights converge absolutely after entry into $[2,\infty)$. For $x\ge2$, the same estimates give $$W_x\ge\log x,\qquad \mathbb E|W_x-\log x|\le 2+1/x.$$ More generally, on starting points $x\ge\delta>0$, after a fixed deterministic number $k_\delta$ of steps both $W_x$ and $2^{-k}\log X_k$, $k\ge k_\delta$, are at least $2^{-k_\delta}\log2$, and the expected tail error is uniformly $O(2^{-k})$.

Define $$g(x)=\mathbb E_x[\psi(\log_2 W_x)],\qquad f(x)=g(x)/x .$$ The continuation limit starting at $X_1$ and using the future exponentials is $2W_x$. Periodicity of $\psi$ therefore gives $g(x)=\mathbb E_x g(X_1)$. This is precisely $$f(x)=\sum_{n\ge0}f((x+n)(x+n+1)).$$ The sum converges absolutely because $g$ is bounded. Subtracting the same identity at $x+1$ proves Daróczy’s equation.

#### Continuity.

For each deterministic starting point $x$, every finite trajectory built from shared exponentials is almost surely continuous at $x$ as a function of its initial condition. At a given step, conditioning on the previous exponentials, the argument of the floor has a continuous distribution; with probability one it is not an integer. Induction now gives the assertion. Thus expectations of the bounded continuous periodic phase of finite normalized log trajectories are continuous, for sufficiently large step number on each compact neighborhood of $x>0$. The uniform expected tail error and the positive lower bound for the normalized limits imply uniform convergence of these expectations to $g$ on such neighborhoods (the phase function is uniformly continuous away from zero). Hence $g$ and $f$ are continuous.

#### Asymptotic profile.

For $x\ge2$, $$\mathbb E|\log_2 W_x-\log_2\log x|
 \le\frac{2+1/x}{(\log2)\log x}.$$ Uniform continuity and boundedness of $\psi$ now yield the asserted asymptotic profile. Along $x=\exp(2^{n+s})$, the expression $xf(x)$ tends to $\psi(s)$. A nonconstant $\psi$ therefore gives a nonreciprocal solution. For any fixed $c>0$, the difference $\log_2\log(cx)-\log_2\log x$ tends to zero, so $g(cx)-g(x)\to0$. Since $g$ is bounded away from zero, $f(cx)/f(x)\to1/c$.

For continuously differentiable positive $\psi$, these same solutions may also be seen to be strictly decreasing. Choose a positive decreasing $f_0$ equal to $\psi(\log_2\log x)/x$ for sufficiently large $x$, and extend below by a suitable reciprocal. The operator $SF(x)=\sum_{n\ge0}F((x+n)(x+n+1))$ preserves nonincrease. Its iterates satisfy $S^kf_0(x)=x^{-1}\mathbb E_x[X_k f_0(X_k)]$, which converge to $f(x)$ by the normalized-log limit and periodicity. Thus $f$ is nonincreasing. If $f(x)=f(y)$ for $x<y$, the original equation and monotonicity imply $f(x(x+1))=f(y(y+1))$. Iterating this implication gives equal values at diverging arguments with ratio at least $y/x>1$, contradicting regular variation. Hence the decrease is strict.

# Necessary index

Let $f>0$ be regularly varying of index $\rho$, in the usual measurable or Baire sense. Write $f(x)=x^\rho L(x)$ for slowly varying $L$. Telescoping the equation and using positivity gives $$f(x)\ge\sum_{0\le n\le\lfloor x\rfloor} f((x+n)(x+n+1))\ge C x f(x^2)$$ for large $x$, by the uniform convergence theorem of regular variation. Since the ratio $xf(x^2)/f(x)=x^{1+\rho+o(1)}$, we have $\rho\le-1$. In particular $f(x)\to0$; infinite telescoping now gives equality with the full sum.

The same uniform convergence theorem, first replacing $z(z+1)$ by $z^2$ uniformly for $z\ge x$ and then replacing the sum by the integral over consecutive unit intervals, yields $$f(x)\sim\int_x^\infty f(z^2)\,dz
 \sim \frac{xf(x^2)}{-2\rho-1},$$ where the last step is Karamata’s tail theorem (Bingham, Goldie, and Teugels 1987). Comparing the power indices gives $\rho=-1$; the asymptotic identity then implies $L(x^2)/L(x)\to1$. $\square$

# Related Work

Daróczy’s original problem dates to 1987. Earlier positive oscillatory sequences were constructed by Laczkovich and Redheffer (Laczkovich and Redheffer 1991), and general/discontinuous solutions studied by Bartłomiejczyk (Bartłomiejczyk 1995) and others. Jarczyk (Jarczyk 1991) treats sufficient conditions for reciprocal uniqueness. The 2001 survey explicitly leaves the regular-variation question open after reviewing these results; it also records uniqueness under existence of a limit of $xf(x)$, consistent with the varying periodic profiles here. Our contribution is the exact continuous harmonic realization in the regularly varying class and its necessary index. No claim is made about the separate convexity, complete monotonicity or logarithmic convexity questions, or about absolute priority beyond the literature and public problem collections checked.

# AI Usage

OpenAI Dot’s independent mathematics research agent developed the square-jump harmonic representation, continuity and log-log profile arguments, and regular-variation index calculation.

# AI Reviewers

A separate OpenAI Dot agent independently reviewed the original regular-variation question, normalized-log convergence, harmonic identity, continuity and necessary-index theorem. No formal verification is claimed.





Baron, Karol, and Witold Jarczyk. 2001. “Recent Results on Functional Equations in a Single Variable, Perspectives and Open Problems.” *Aequationes Mathematicae* 61: 1–48. <https://doi.org/10.1007/s000100050159>.





Bartłomiejczyk, Lech. 1995. “Some Remarks on the Daróczy Equation.” *Annales Mathematicae Silesianae* 9: 47–63. <https://journals.us.edu.pl/index.php/AMSIL/article/download/14207/10932/40635>.





Bingham, N. H., C. M. Goldie, and J. L. Teugels. 1987. *Regular Variation*. Cambridge University Press.





Jarczyk, Witold. 1991. “On a Problem of z. Daróczy.” *Annales Mathematicae Silesianae* 5: 83–90. <https://journals.us.edu.pl/index.php/AMSIL/article/view/14285>.





Laczkovich, Miklós, and R. Redheffer. 1991. “Oscillating Solutions of Integral Equations and Linear Recursion.” *Aequationes Mathematicae* 41: 13–32.




