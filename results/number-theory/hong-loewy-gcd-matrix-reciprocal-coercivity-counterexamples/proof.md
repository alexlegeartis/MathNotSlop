::: slopquestion
Does reciprocal summability or strong growth of the arithmetic weight imply a positive limit of the smallest GCD-matrix eigenvalue (Question 4.3 and Conjecture 4.4)?
:::

# Power GCD matrices

Fix $0<\varepsilon\le1/2$. For a finite prime pool $P$, let $D(P)$ consist of all squarefree products of its primes, including one. The power GCD matrix on $D(P)$ is a tensor product of $$K_p=\begin{pmatrix}1&1\\1&a_p\end{pmatrix},\qquad a_p=p^\varepsilon.$$ Use test vector $v_p=(1,-1/a_p)$. Its Rayleigh quotient and the reciprocal mass of $\{1,p\}$ are $$r_p=\frac{1-1/a_p}{1+1/a_p^2},\qquad b_p=1+1/a_p.$$ Thus for the tensor vector the Rayleigh quotient is $R(P)=\prod_p r_p$, and the reciprocal mass is $B(P)=\prod_p b_p$. In particular $$B(P)R(P)\le\prod_{p\in P}(1-p^{-2\varepsilon}) .$$ The normalized tensor vector's coordinate sum is $\sigma(P)=\prod_{p\in P}(1-p^{-\varepsilon})/\sqrt{1+p^{-2\varepsilon}}$. As $P$ exhausts primes outside any finite set, $B(P)\to\infty$, $B(P)R(P)\to0$, and $\sigma(P)\to0$ by divergence of $\sum_p1/p$.

Choose disjoint prime supports inductively. At stage $j$, choose a fresh prime $q_j$, then a finite pool $P_j$ excluding it and all previously used primes, with $$2^j B(P_j)>\max(\text{previous elements})^\varepsilon,\quad
 B(P_j)R(P_j)\le2^{-2j}q_j^{-\varepsilon},
 \quad \sigma(P_j)\le2^{-j}.$$ For $j=1$ take the previous maximum to be one. Let $C_j=q_j^{m_j}$, with $m_j$ minimal so $C_j^\varepsilon\ge2^jB(P_j)$. Then $C_j^\varepsilon<q_j^\varepsilon2^jB(P_j)$. The block $C_jD(P_j)$ lies strictly after all previous blocks. Its reciprocal mass is at most $2^{-j}$; its normalized within-block tensor vector $w_j$ has quotient at most $2^{-j}$.

The sorted union gives a sequence $(x_i)$ with $\sum_i x_i^{-\varepsilon}\le1$. Distinct blocks have gcd one, so their cross-form on the normalized vectors is $\sigma(P_i)\sigma(P_j)$. On the span of $w_J,\ldots,w_{J+q-1}$, extended by zero to the containing prefix, unit vectors have Rayleigh quotient at most $$2^{-J}+\left(\textstyle\sum_{j=J}^{J+q-1}|t_j|2^{-j}\right)^2
 \le 2^{-J}+q2^{-2J},$$ where $\sum_jt_j^2=1$. The GCD matrices are positive by the divisor Gram factorization with $J_\varepsilon(d)=d^\varepsilon\prod_{p\mid d}(1-p^{-\varepsilon})>0$. Courant--Fischer and interlacing therefore imply convergence of every fixed $q$-th smallest eigenvalue to zero. This disproves Conjecture 4.4.

# Strong growth and positive integer increments

For an integer $A\ge2$, define a multiplicative function by $f(1)=1$ and on each prime $$f(p)=p^{2A},\quad f(p^2)=p^{2A}+1,\quad f(p^k)=p^{Ak}\quad(k\ge3).$$ Its prime-power values are increasing integers, $f(n)\ge n^A$, and all values of the multiplicative function $f*\mu$ are at least one, since its prime-power values are adjacent differences. This satisfies the class condition of Hong--Loewy everywhere.

For a finite prime pool $P$, take all products with exponents one or two. The GCD matrix with kernel $f$ is the tensor product of $$\begin{pmatrix}F_p&F_p\\F_p&F_p+1\end{pmatrix},\qquad F_p=p^{2A}.$$ The tensor of local unit vectors $(1,-1)/\sqrt2$ has coordinate sum zero and Rayleigh quotient $2^{-|P|}$. Choose pairwise disjoint pools $P_j$, of sizes at least $j$, whose primes exceed all previous block elements. On the sorted union, $f(x_i)\ge x_i^A$ and $\sum_i 1/f(x_i)\le\zeta(A)$. The zero-sum test vectors have exactly vanishing cross-forms between blocks (gcd one). The same minmax/interlacing argument gives every fixed small eigenvalue tending to zero. Each finite GCD matrix is positive definite by the divisor Gram factorization: columns indexed by the sorted sequence elements form a triangular invertible submatrix, with positive weights. Hence both universal conditions of Question 4.3 fail already for the admissible pair $(c,d)=(1,0)$.

# Related work and scope {#related-work-and-scope .unnumbered}

Hong and Loewy [@hl] use tensor products and interlacing in their original work; here the reciprocal mass and Rayleigh quotient are compensated by prime-block scaling, and the second example has integer-valued increments. Altınışık [@alt] proved the distinct earlier conjecture for power exponents greater than one. We do not classify the range $1/2<\varepsilon\le1$ or all convolution parameters, or answer the separate classification questions 4.1 and 4.2.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the tensor-block reciprocal-mass compensation and integer plateau construction, checked source scope and drafted the proof. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked both original questions, positivity, block mass and Rayleigh estimates, and minmax/interlacing.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
