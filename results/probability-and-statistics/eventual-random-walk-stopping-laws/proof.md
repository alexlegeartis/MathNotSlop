# Question and result

Let $S$ be the simple symmetric random walk in its natural filtration. A stopping time $T$ is standard if the stopped walk is uniformly integrable. Ackermann, Lorang, and Roynette (Ackermann, Lorang, and Roynette 2004, 939, Open problem) ask when, for a given generating polynomial, enlarging the support produces a terminal law $S_T$ independent of $T$ for such a stopping time. Their condition is that the inverse series of the generating polynomial, in reciprocal coordinates, have nonnegative coefficients. It is not sufficient at every initial support size (Ackermann, Lorang, and Roynette 2004, Remark 3.3).

Write the given integer generating polynomial as $\widehat B(z)=z^\mu B(1/z)$, where $B(y)=\sum_{i=0}^\mu b_i y^i$, $b_0=1$. Set $q_k=[y^k]B(y)^{-1}$. The inverse-series condition in the question is exactly $q_k\ge0$, since $1/\widehat B(1/y)=y^\mu/B(y)$. For $n\ge2\mu$ the proposed distribution $L_n$ at positions $n-2j$ has weights $$\Pi_n(t)=(1+t)^n B\!\left(\frac{t}{(1+t)^2}\right)
          =\sum_{j=0}^n \pi_{n,j}t^j$$ before normalization (Ackermann, Lorang, and Roynette 2004, Eq. (3.22)).



**Theorem 1**. *Assume $B(y)\ge b_*>0$ on $[0,1/4]$ and $q_k\ge0$ for every $k$. Then $L_n$ is a stopping distribution for every sufficiently large integer $n$. More explicitly, for $\mu\ge1$ set $C_B=\sum_{i=0}^{\mu}|b_i|$, $y_0=(8C_B)^{-1}$. It suffices that $$n\ge \max\!\left\{4\mu^2,\ 
         \left\lceil\frac{12\mu^2 C_B}{b_*y_0^\mu}\right\rceil\right\}.$$*



The hypotheses cover the exact open problem. For the initially given weights $\pi_{m,j}$ in that problem, (N1)–(N3) imply they are nonnegative and the two endpoint weights are 1. Substituting $t=x/(1-x)$ shows $$B(x(1-x))=\sum_j\pi_{m,j}\,x^j(1-x)^{m-j}
 \ge x^m+(1-x)^m\ge 2^{1-m}.$$ Thus one can take $b_*=2^{1-m}$. If $\mu=0$, then $B=1$ and deterministic stopping gives the conclusion. Conversely, if any $L_n$ is realized, its nonnegative weights give the same strict positivity of $B$, and the inverse coefficients are necessarily nonnegative by the source’s Wald identity. The threshold is conditional on the given coefficient positivity; no decision procedure for that positivity is asserted.

# Uniform binomial smoothing

By Pringsheim’s theorem (Flajolet and Sedgewick 2009), the power series $1/B$ has radius greater than $1/4$: a finite radius would be a singularity at the positive real endpoint, and $B$ has no zero on $[0,1/4]$. Define $$P_k(y)=B(y)\sum_{r\ge1}q_{k+r}y^r
       =\sum_{r=1}^\mu q_{k+r}y^r
                  \left(\sum_{i=0}^{\mu-r} b_i y^i\right),\qquad k\ge0.$$ To see the finite equality, the coefficient of degree $h>\mu$ in the left hand side vanishes by the inverse recurrence; at $h\le\mu$ it is $\sum_{i=0}^{h-1}b_iq_{k+h-i}$. In particular $P_0=1-B$. The source’s residual polynomials in Eqs. (3.28)–(3.29), in the variable $t$ equal to the square of their variable, are $$\Theta_{n,k}(t)=(1+t)^n P_k\!\left(\frac{t}{(1+t)^2}\right).$$ Its Theorem 3.1 requires these polynomials to have nonnegative coefficients at every $k$. We verify this with one $n$ for all $k$.

For $0\le j\le n$, write $x=j/n$, $y=x(1-x)$. Use $(u)_h=u(u-1)\cdots(u-h+1)$, and let out-of-range binomial coefficients be zero. The normalized coefficient of the binomially smoothed monomial $y^h$ is $$R_{n,j,h}
 =\frac{\binom{n-2h}{j-h}}{\binom nj}
 =\frac{(j)_h(n-j)_h}{(n)_{2h}}.$$ For $n\ge4\mu^2$ and $0\le h\le\mu$ one has $$\label{err}
 |R_{n,j,h}-y^h|\le \frac{6\mu^2}{n}.$$ Indeed, divide the numerator and denominator by $n^{2h}$. The numerator is a product of the factors $x-i/n$, $1-x-i/n$, $0\le i<h$, each of absolute value at most 1. Telescoping against the product with $i=0$ costs at most $h(h-1)/n$. The denominator differs from 1 by at most $2\mu^2/n$ and is at least $1/2$, giving <a href="#err" data-reference-type="eqref" data-reference="err">[err]</a>.

For $y\le y_0$, consider the basis summand indexed by $r$ in the finite formula for $P_k$. If $R_{n,j,r}>0$, then for $r+i\le\mu$, $$\frac{R_{n,j,r+i}}{R_{n,j,r}}
   =\frac{(j-r)_i(n-j-r)_i}{(n-2r)_{2i}}
   \le (4y)^i.$$ When positive, the numerator is at most $[j(n-j)]^i$ and the denominator is at least $(n/2)^{2i}$; a zero numerator already satisfies the bound. If $R_{n,j,r}=0$, all the higher terms vanish. Hence the normalized coefficient of this basis summand, before its factor $q_{k+r}$, is at least $$R_{n,j,r}\!\left(1-\sum_{i=1}^{\mu-r}|b_i|(4y)^i\right)
 \ge \tfrac12 R_{n,j,r}.$$ This follows from $4y\le1$ and $4yC_B\le1/2$. The sum with nonnegative factors $q_{k+r}$ is nonnegative.

For $y\ge y_0$ put $S_k=\sum_{r=1}^\mu q_{k+r}$. The inverse-tail formula gives $P_k(y)\ge b_*S_k y_0^\mu$. The finite formula bounds the sum of absolute monomial coefficients of $P_k$ by $C_B S_k$. By <a href="#err" data-reference-type="eqref" data-reference="err">[err]</a>, the normalized coefficient differs from $P_k(y)$ by at most $6\mu^2 C_B S_k/n$, so the stated threshold makes it nonnegative. This also covers $S_k=0$. Thus every residual coefficient has the required sign. Applying <a href="#err" data-reference-type="eqref" data-reference="err">[err]</a> to $B$ itself, using $B\ge b_*$, gives nonnegative weights $\pi_{n,j}$. The identity $P_0=1-B$ gives $\pi_{n,j}\le\binom nj$; symmetry and the endpoint weights 1 hold directly. All of (N1)–(N3) follow.

For completeness the independent formal time variable in the source criterion is legitimate: set $\mathbb P(V=n+2k)=B(1/4)q_k4^{-k}$, whose total is 1, and give $U$ the law $L_n$ independently. With $y=(4\cosh^2\lambda)^{-1}$, $$\mathbb E e^{\lambda U}=
 \frac{\cosh^n(\lambda)B(y)}{B(1/4)},\qquad
 \mathbb E[(\cosh\lambda)^{-V}]=
 \frac{B(1/4)}{\cosh^n(\lambda)B(y)}.$$ Thus the hypotheses of Proposition 3.2 and Theorem 3.1 of (Ackermann, Lorang, and Roynette 2004) apply without already having a stopping time, and the criterion gives the claimed natural-filtration realization.

#### The path-count interpretation.

Equivalently, at time $n+2k$ stop $q_k\pi_{n,j}$ surviving histories at position $n-2j$. The recurrence $\Theta_{n,0}=(1+t)^n-\Pi_n$ and $$\Theta_{n,k}=\frac{(1+t)^2}{t}\Theta_{n,k-1}-q_k\Pi_n \qquad(k\ge1)$$ is the original retained-path recurrence in polynomial form. It follows directly from $P_{k-1}/y-q_k B=P_k$. Residual endpoints vanish; extending by two steps and selecting histories is possible by nonnegativity. The absorbed masses factor as $2^{-n-2k}q_k\pi_{n,j}$ and sum to 1, giving independence. The stopped walk is bounded in absolute value by $n$, so it is standard.

# Related work

Ackermann, Lorang, and Roynette (Ackermann, Lorang, and Roynette 2004) give the generating-polynomial description, the residual path-count test, examples in which inverse positivity alone fails at the initial $n$, and a classification of the generating polynomials of degree at most two. The argument here handles arbitrary degree by one binomial smoothing which controls all residuals. It does not classify the laws possible at each small fixed $n$, or those for other increments.

# AI Usage

OpenAI Dot developed the finite inverse-tail decomposition and the uniform binomial smoothing bounds, treating the central and endpoint coefficients separately and deriving an explicit threshold.

# AI Reviewers

An independent OpenAI research agent checked the exact source question, the power-series convergence and residual identities, uniform coefficient and endpoint estimates, and the normalization and independent-time hypotheses of the stopping criterion.





Ackermann, Christophe, Gérard Lorang, and Bernard Roynette. 2004. “Independence of Time and Position for a Random Walk.” *Revista Matemática Iberoamericana* 20 (3): 893–952. <https://doi.org/10.4171/RMI/410>.





Flajolet, Philippe, and Robert Sedgewick. 2009. *Analytic Combinatorics*. Cambridge University Press. <https://doi.org/10.1017/CBO9780511801655>.




