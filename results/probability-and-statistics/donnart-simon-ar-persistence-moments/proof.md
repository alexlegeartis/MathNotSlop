# Original question

Let $V_0=0$ and $V_n=\theta V_{n-1}+\xi_n$ have i.i.d. atomless innovations, with $p_n=\Pr(V_1\ge0,\ldots,V_n\ge0)$ and $p_0=1$. Thomas Simon announced a conjecture that the first-passage probabilities for positive $\theta$ are completely monotone (Simon 2025). Donnart and Simon (Donnart and Simon 2026) later asked for the equivalent moment representation of the persistence sequence.

> For $\theta\in(0,1)$ with continuous innovations, is there a random $X_\theta\in[0,1]$ such that $p_n=\mathbf E X_\theta^n$ for all $n\ge0$? *[Simon, IHES, November 2025](https://indico.math.cnrs.fr/event/15307/contributions/14655/); [Donnart–Simon, 2026, Section 4.2, equation (26)](https://arxiv.org/html/2604.05670v1#S4.SS2).*

The statement here concerns general continuous innovations, not the bi-exponential or symmetric uniform cases considered in the literature.



**Theorem 1**. *Take $k=\sqrt6$, $C=(1/k+1/2)^{-1}$, and innovation density $$f(x)=
 \begin{cases}
 Ce^{kx},&x<0,\\
 C(1-x),&0\le x\le1,\\
 0,&x>1.
 \end{cases}$$ It is centered and log-concave. For every $0<\theta\le10^{-16}$, the matrix $H=(p_{i+j+1})_{0\le i,j\le2}$ has negative determinant. In particular, $(p_n)$ is not a Hausdorff moment sequence.*



Normalization follows by integration, and the positive and negative first moments are both $C/6$. The log density is affine to the left of zero and concave to its right, with a downward slope jump. A probability measure $\mu$ on $[0,1]$ representing the $p_n$ would make $H$ positive semidefinite, because its quadratic form would be $\int x(\sum_i a_i x^i)^2\,d\mu(x)$.

# The killed operator

Let $K_\theta$ be the transition operator of the chain killed at a negative value. For $0\le x\le2$ and $0\le\theta\le1/4$, a surviving transition remains in $[0,2]$, and a change of variables gives $$\begin{aligned}
 K_\theta F(x)
 &=C\int_0^1(1-y)F(y+\theta x)\,dy\\
 &\quad+C\theta x\int_0^1 F((1-t)\theta x)e^{-kt\theta x}\,dt .
\end{aligned}$$ Thus $p_n=(K_\theta^n1)(0)$. This formula also gives analytic extensions on $\lvert\theta\rvert\le1/4$, $\lvert x\rvert\le2$. The arguments of $F$ have modulus at most $3/2$, and the operator norm in the sup norm on the $x$-disk is bounded by $C(1/2+e^{k/2}/2)<3$. Consequently $\lvert p_n(\theta)\rvert\le3^n$ on this parameter disk.

Write $e_i(x)=x^i$ and $M_i=C/((i+1)(i+2))$, with $p=M_0$. The coefficient of $e_r$ in $K_\theta e_i$ is $\theta^r L_{ri}$ with $L_{ri}$ independent of $\theta$, as is seen by expanding the two integrals. In particular $$L_{\{0,1,2\},\{0,1,2\}}=
 \begin{pmatrix}
 p&M_1&M_2\\
 C&p&2M_1\\
 -kC/2&C/2&p
 \end{pmatrix},
 \qquad
 \det L_{\{0,1,2\},\{0,1,2\}}=-kC^3/144.$$ Only the expansion of the negative-innovation term uses the left derivative of $f$ at zero.

# The negative determinant

Factor $H=O K V$, where $O_{ir}=(K_\theta^i e_r)(0)$, $0\le i\le2$, and $V_{rj}$ is the coefficient of $e_r$ in $K_\theta^j1$, $0\le j\le2$; the middle matrix has entries $\theta^r L_{ri}$. To compute the determinant modulo $\theta^9$, one can retain monomials of degrees 0 through 8. Higher rows are divisible by $\theta^9$; omitting them at any application of the bounded operator changes each entry of $H$ by $O(\theta^9)$.

In the double Cauchy–Binet expansion, index triples $I,J$ of the row and column of $K$ must both contain zero, by the first row of $O$ and first column of $V$. If $I=\{0,i,j\}$ and $J=\{0,r,s\}$, then $\det O_I=O(\theta)$ (subtract $p$ times row 1 from row 2), $\det V_J=O(\theta^{r+s+1})$ (subtract $p$ times column 1 from column 2), and $\det K_{I,J}=\theta^{i+j}\det L_{I,J}$. The unique possible term of order eight is therefore for $I=J=\{0,1,2\}$. For those indices the leading terms are $$\begin{aligned}
 \det O_I
 &=\theta M_1(2M_1^2-pM_2)+O(\theta^2)
   =\theta C^3/432+O(\theta^2),\\
 \det V_J
 &=\theta^4 C(C^2+kCp)/2+O(\theta^5),\\
 \det K_{I,J}
 &=-\theta^3 kC^3/144.
\end{aligned}$$ The first identity uses the first-order term $\theta M_1 L_{1,\bullet}$ of row 2 after the row subtraction. For the second, the subtracted column has coefficient $\theta^{r+1} C L_{r1}$ in row $r$ to leading order, whereas column 1 has coefficient $\theta^r L_{r0}$. Combining gives $$\det H
 =-\frac{k(1+k/2)C^9}{124416}\,\theta^8
     +O(\theta^9).$$ Its negative coefficient has magnitude larger than $1/31104$, since $k>2$ and $C>1$. On $\lvert\theta\rvert=1/4$ each determinant product has absolute value at most $3^9$, so the remaining Taylor terms, divided in absolute value by $\theta^8$, are bounded by $6\cdot12^9\theta/(1-4\theta)$. For $0<\theta\le10^{-16}$ this is smaller than $1/32768$, proving strict negativity.

# First-passage probabilities

Let $T=\inf\{j\ge1:V_j<0\}$ and $q_n=\Pr(T=n+1)$. If $q_n=\int x^n\,d\nu(x)$ for a nonnegative measure on $[0,1]$, then summability excludes an atom of $\nu$ at 1 and $$p_n=\Pr(T=\infty)+\sum_{j\ge n}q_j
     =\Pr(T=\infty)+\int_{[0,1)}\frac{x^n}{1-x}\,d\nu(x).$$ This would represent the $p_n$, a contradiction. Conversely a representation of $p_n$ immediately gives one for $q_n=p_n-p_{n+1}$ by multiplication by $1-x$. The two failures are thus equivalent.

# Related Work

Donnart and Simon prove log-convexity of the first-passage law for log-concave innovations at positive $\theta$, and obtain moment representations for bi-exponential innovations (Donnart and Simon 2026). Their discussion also points to the exact theory of symmetric uniform innovations (Alsmeyer et al. 2023). The negative shifted determinant above refutes the proposed general Hausdorff moment representation; it does not contradict log-convexity or the positive results for those special laws.

# AI Usage

OpenAI Dot constructed the centered log-concave innovation law, derived the leading Hankel determinant by an operator expansion, and bounded the Taylor remainder to give an explicit range of coefficients.

# AI Reviewers

An independent OpenAI research agent checked the operator expansion, unique lowest-order determinant term, quantitative analytic remainder, and exact scope of the proposed moment representation.





Alsmeyer, Gerold, Alin Bostan, Kilian Raschel, and Thomas Simon. 2023. “Persistence for a Class of Order-One Autoregressive Processes and Mallows–Riordan Polynomials.” *Advances in Applied Mathematics* 150: 102555. <https://doi.org/10.1016/j.aam.2023.102555>.





Donnart, Titouan, and Thomas Simon. 2026. “Persistence Probabilities of Autoregressive Chains with Continuous Innovations.” <https://arxiv.org/abs/2604.05670>.





Simon, Thomas. 2025. “Persistence Probabilities for Auto-Regressive Markov Chains.” IHES, Combinatorics and Arithmetic for Physics. <https://indico.math.cnrs.fr/event/15307/contributions/14655/>.




