# An Injective Entire Almost-Periodic Planar Function (2004)

Bayart, Finet, Li and Queffélec asked whether an almost-periodic mapping from the real line to the complex plane can be injective. We construct such a mapping as a limit of periodic trigonometric polynomials with nested periods and a common bounded frequency band. The limit is entire of exponential type, has an absolutely convergent Bohr--Fourier series, and its derivative is nonzero at every real point.

## Original question

Can an almost-periodic function $f:\mathbb R\to\mathbb C$ be injective?

Source: Bayart, Finet, Li and Queffélec, Section 5(a), p. 24 of the [2004 preprint](https://arxiv.org/pdf/math/0410351v1#page=24); published p. 67 of  ([Bayart et al. (2008)](https://arxiv.org/abs/math/0410351v1)).

The question arose from the noninjectivity of analytic almost-periodic functions on open strips (see Favard  (Favard (1933))). We answer it affirmatively, with bounded frequencies and a regular real trace.

### Theorem.
There exists an entire function

$$

 F(z)=\sum_{\lambda\in\Gamma\cap[-\omega,\omega]}
 c_\lambda e^{i\lambda z},
 \qquad
 \omega=\frac{\pi}{2},\quad
 \Gamma=\omega\mathbb Z[1/3],\quad \sum_\lambda |c_\lambda|<\infty,

$$

such that $F|_{\mathbb R}$ is injective and $F'(t)\ne0$ for every $t\in\mathbb R$.
Moreover, $F$ is a uniform limit on every closed horizontal strip of trigonometric polynomials of periods $4\cdot3^r$. In particular its exponential type is at most $\omega$.

## Polynomial refinements in a fixed rectangle
Set $L_r=3^r$ for $r\ge0$, and put

$$

 T_r(z)=\frac{1+\sin(\omega z/L_r)}2,\qquad
 P(u)=\frac{1+3(2u-1)-4(2u-1)^3}{2}.

$$

The triple-angle identity gives $T_r=P\circ T_{r+1}$, and $P$ maps $[0,1]$ into itself.

Write $\mathcal R=[0,1]\times[-1,1]$. Start with the polynomial map $H_0(u,v)=u+iv$. After $H_r$ is fixed, choose real numbers $0<\epsilon_r<1/2$ and $0<\delta_r<1$, and define

$$

 J_r(u,v)=
 \left(\epsilon_r+(1-2\epsilon_r)P(u)+\frac{\epsilon_r v}{2},
       \ \delta_r(2u-1)\right),
 \qquad H_{r+1}=H_r\circ J_r.

$$

The first coordinate of $J_r(\mathcal R)$ lies in $[\epsilon_r/2,1-\epsilon_r/2]$, and the second in $[-\delta_r,\delta_r]$. Thus $J_r(\mathcal R)\subset\mathcal R$. Its second coordinate determines $u$ and then its first determines $v$; its real Jacobian determinant is $-\epsilon_r\delta_r\ne0$. Induction shows that every $H_r$ is injective on $\mathcal R$, has nonsingular real differential there, and has total degree at most $3^r$.

Extend the polynomial expressions to complex arguments and let

$$

 F_r(z)=H_r(T_r(z),0).

$$

Since $T_r$ is strictly increasing with positive derivative on $(-L_r,L_r)$, the real trace of $F_r$ on this interval is injective and has nonzero derivative. By the degree bound, $F_r$ is a trigonometric polynomial with frequencies $k\omega/L_r$, $|k|\le 3^r$. The frequency band $[-\omega,\omega]$ therefore remains unchanged throughout the construction, while the periods $4L_r$ tend to infinity.

## Uniform control and passage to the limit
For a finite exponential sum $G(z)=\sum_\lambda d_\lambda e^{i\lambda z}$ with distinct real frequencies, use the norm $\|G\|_{\mathcal A}=\sum_\lambda |d_\lambda|$.

At the formal parameter values $\epsilon_r=\delta_r=0$ we have $J_r(u,v)=(P(u),0)$, so the resulting next function is exactly $F_r$. On the common finite frequency lattice for $F_{r+1}$ and $F_r$, the coefficients are polynomial functions of the two parameters. Accordingly, positive choices of both parameters can make $\|F_{r+1}-F_r\|_{\mathcal A}$ arbitrarily small.

For each $j\ge1$ put

$$

\begin{split}
 g_j&=\min_{\substack{s,t\in[-j,j]\\|s-t|\ge1/j}}
          |F_j(s)-F_j(t)|,\\
 h_j&=\min_{t\in[-j,j]} |F'_j(t)|.
\end{split}

$$

Both numbers are positive because $j<L_j$ and the minima are over compact sets. Choose the first increment with norm at most $1$. For each $r\ge1$, choose the next two positive parameters so that

$$

 \|F_{r+1}-F_r\|_{\mathcal A}
 \le 2^{-r-4}
 \min\bigl(1,g_1,\ldots,g_r,h_1/\omega,\ldots,h_r/\omega\bigr).

$$

The right-hand side is positive and depends only on stages already constructed.

All coefficient vectors belong to $\ell^1(\Gamma)$ and have summable successive differences. They therefore converge in that space to coefficients $(c_\lambda)$ supported on the same bounded band. On a strip $|\operatorname{Im}z|\le b$, every exponential in this band is bounded by $e^{\omega b}$ in modulus. The resulting infinite series thus converges uniformly on every such strip, as do the $F_r$ towards it. It defines an entire function satisfying

$$

 |F(z)|\le \|c\|_1e^{\omega|\operatorname{Im}z|}.

$$

The same argument for the differentiated series applies because $|\lambda|\le\omega$. Uniform convergence on the real axis of periodic trigonometric polynomials implies Bohr almost-periodicity (indeed, limit-periodicity).

Finally, if $s\ne t$ are real, choose $j\ge1$ with $s,t\in[-j,j]$ and $|s-t|\ge1/j$. The choice of increments yields

$$

 \|F-F_j\|_{\infty,\mathbb R}
 \le g_j\sum_{r=j}^\infty2^{-r-4}\le g_j/16.

$$

Consequently $|F(s)-F(t)|\ge 7g_j/8>0$. For any real $t$, choosing $j\ge\max(1,|t|)$ similarly gives $|F'(t)|\ge15h_j/16>0$. This proves the theorem.

Rescaling the argument of $F$ gives the same conclusions with any prescribed positive upper bound on the exponential type.

## Related Work
The question appears in the October 2004 preprint  ([Bayart et al. (2008)](https://arxiv.org/abs/math/0410351v1); Section 5(a)), its 2008 journal version, and Queffélec's 2007 survey  ([Queffélec (2007)](https://www.impan.pl/shop/en/publication/transaction/download/product/85872); item 5). Fischer  ([Fischer (1998)](https://doi.org/10.1023/A:1022826301687); Section 10) had previously constructed an injective almost-periodic map using four complex components; that construction does not give a single complex-valued injective function. The present construction uses a nested sequence of two-real-dimensional polynomial maps to obtain a scalar complex-valued limit without widening its Fourier band. The inaccessible full Fischer copy limits comparison to the indexed original pages. The result asserts injectivity of the real trace, not injectivity on an open complex strip or continuity of the inverse in the Euclidean subspace topology. No absolute priority assertion is intended.

## AI Usage
An OpenAI research agent derived the triple-angle polynomial refinement and coefficient-norm convergence argument, checked the exact original question and examined related literature.
## AI Reviewers
An independent OpenAI mathematical reviewer verified the construction and its stated scope. No formal verification is claimed.

## References

- [Bayart et al. (2008)](https://arxiv.org/abs/math/0410351v1)
- [Queffélec (2007)](https://www.impan.pl/shop/en/publication/transaction/download/product/85872)
- [Fischer (1998)](https://doi.org/10.1023/A:1022826301687)
- Favard (1933)
