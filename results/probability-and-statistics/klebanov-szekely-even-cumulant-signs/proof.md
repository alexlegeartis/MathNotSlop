# Proof

## The conjecture

 The conjecture on p. 51 of
Klebanov and Székely [@ks], Section 4.1, asserts eventual strict
positivity of the even cumulants of a non-Gaussian law whose
characteristic function is entire and has no zeros. The abstract states
the stronger assumption relaxation of having no zeros on the real axis.
We give a counterexample to both. Their example in Section 4.2 has real
zeros and addresses the hypothesis of their separate Gaussian
characterization theorem.

::: theorem
**Theorem 1**. *There is a strictly increasing sequence of even integers
$k_j\ge4$ such that, for every sequence $\varepsilon_j\in\{-1,1\}$, a
symmetric real random variable $Y$ has a strictly positive entire
density, entire zero-free characteristic function, and
$$\varepsilon_j\kappa_{k_j}(Y)>1 \qquad(j\ge1).$$*
:::

The subsequence can be chosen independently of the prescribed signs. No
prescription of signs at every consecutive even order is asserted.
## A classical polynomial block

 Let
$$P_-(u)=u-u^2/4+u^3+u^4,\qquad P_+(u)=u.$$ The first is a classical
Raikov--Lévy example (see Lukacs [@lukacs Section 8.2, equations
(8.2.17)--(8.2.20)]). We give the positivity check for completeness. Set
$Q=1+P_-$. The coefficient arrays of $(4Q)^2$ and $(4Q)^3$, in
increasing degree order, are $$\begin{split}
 &(16,32,8,24,65,24,8,32,16),\\
 &(64,192,144,160,540,492,191,492,540,160,144,192,64).
 \end{split}$$ Every integer $m\ge2$ is a nonnegative combination of $2$
and $3$, so every $Q^m$ for $m\ge2$ has nonnegative coefficients. In
$e^{P_-}=e^{-1}e^Q$ the only possible negative coefficient occurs at
degree two, from $Q$; the actual coefficient there is $1/2-1/4>0$.
Consequently for either sign and $r>0$,
$$G_{\pm,r}(u)=\exp(P_\pm(ru)-P_\pm(r))$$ is an entire probability
generating function: its nonnegative coefficients sum to one at $u=1$.
If $X$ is the corresponding nonnegative integer variable multiplied by
$a>0$, it has entire moment generating function with logarithm
$$K_{\pm,r,a}(z)=P_\pm(r e^{az})-P_\pm(r).$$ The $k$th cumulants of the
minus and plus blocks are, respectively,
$$a^k(r-2^k r^2/4+3^k r^3+4^k r^4),\qquad a^kr.$$ Choose $r=e^{-k/2}$.
The ratios of the three positive terms to the magnitude of the negative
term in the first formula are
$$4(e^{1/2}/2)^k,\quad 4(3/(2e^{1/2}))^k,\quad 4(2/e)^k.$$ They tend to
zero. For all sufficiently large $k$ the minus block cumulant is at most
$-(2a/e)^k/8$, while the plus block cumulant is $(a/\sqrt e)^k$. -2.8ex
-0.8ex -.2ex 1.45ex .2exAn entire sum with sign control Fix $a_j=10^j$.
Inductively choose the even orders $k_j$ (and set $r_j=e^{-k_j/2}$),
without yet choosing the signs. For any of the finitely many previous
sign patterns, the absolute sum of cumulants of the first $j-1$ blocks
at order $k$ is bounded by $$C_j (4a_{j-1})^k \quad(j\ge2)$$ for a
finite $C_j$ independent of $k$. The growth bases of the two candidate
dominant magnitudes at stage $j$ exceed $4a_{j-1}$, by factors $5/e$ and
$5/(2\sqrt e)$ respectively. Choose $k_j$ so large that either block's
target cumulant dominates the previous sum in absolute value by at least
$2$. For $j=1$, take the previous sum to be zero. Require also, for both
signs, $$\begin{split}
 &r_j\le2^{-j},\quad
 \sup_{|z|\le j}|K_{\pm,r_j,a_j}(z)|\le2^{-j},\\
 &|K_{\pm,r_j,a_j}^{(k_i)}(0)|\le2^{-j}\quad (i<j).
 \end{split}$$ These are finitely many constraints. They hold for
sufficiently large $k_j$ because $a_j$ is fixed during its selection and
$r_j e^{j a_j}\to0$. Choose $k_j>k_{j-1}$ in this process.

For a prescribed sign sequence let $X_j$ be independent blocks with the
corresponding signs, and write $K_j$ for their log moment generating
functions. The probability $P(X_j\ne0)=1-e^{-P_{\varepsilon_j}(r_j)}$ is
bounded by a constant times $r_j$, so $X=\sum_j X_j$ is finite a.s. The
series $K=\sum_j K_j$ converges uniformly on compact subsets of
$\mathbb C$ and is entire. For real $z\ge0$ use monotone convergence for
$e^{z\sum_{j\le n}X_j}$, and for $z<0$ use bounded convergence. This
gives $E e^{zX}=e^{K(z)}$ on the real line. All exponential moments are
finite, so its moment generating function is entire and the identity
extends to complex $z$. In particular its characteristic function is
entire and zero-free.

Normal convergence also permits differentiation term by term. At order
$k_j$ the contributions of later blocks have total absolute value at
most $\sum_{l>j}2^{-l}<1$, whereas the stage-$j$ block's signed
contribution exceeds earlier terms by at least two. Thus
$\varepsilon_j\kappa_{k_j}(X)>1$.

Take an independent copy $X'$ and an independent standard Gaussian $Z$,
and set $Y=X-X'+Z$. Its even cumulants of order at least four are twice
those of $X$; it is symmetric and non-Gaussian. Its characteristic
function is $\exp(K(it)+K(-it)-t^2/2)$, hence entire and zero-free. Its
density is the convolution of $X-X'$ with a standard Gaussian. It is
strictly positive on the real line and extends to an entire function,
since for real $w$ the absolute value of $e^{-(z-w)^2/2}$ is bounded by
$e^{(\operatorname{Im} z)^2/2}$, uniformly for $z$ in compact sets. This
proves the theorem.

#### Scope.

Choosing all signs negative refutes the original conjecture. The block
polynomial is classical; the construction uses infinitely many scaled,
rare blocks and a diagonal choice of cumulant orders. It neither
contradicts the known positivity for infinitely divisible laws nor
asserts a result about all consecutive orders.

#### AI Usage.

OpenAI Dot derived the construction and checked the primary conjecture
and classical block.

#### AI Reviewers.

Independent mathematical review verified the sign domination, compact
convergence, Gaussian smoothing and exact polynomial coefficients.
