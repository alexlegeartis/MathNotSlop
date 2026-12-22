# Conjecture and recurrence test

> When does the sequence of polynomials induced by consecutive Jacobi polynomials form an orthogonal sequence? *Gautschi and Li (1993), Section 5, p. 198 (Gautschi and Li 1993). Paraphrased.*

Let $d\sigma(t)=(1-t)^\alpha(1+t)^\beta\,dt$ on $(-1,1)$, with $\alpha,\beta>-1$. If $\pi_k$ is the degree-$k$ monic orthogonal polynomial for $d\sigma$, let $\hat\pi_{n,n-1}$ be the degree-$n$ monic orthogonal polynomial for $\pi_{n-1}^2d\sigma$, and set $\hat\pi_{0,-1}=1$. Gautschi and Li (Gautschi and Li 1993, sec. 5, p. 198) conjectured that this cannot be an orthogonal sequence unless $|\alpha|=|\beta|=1/2$. They proved sufficiency. Their preceding Gegenbauer conjecture (pp. 196–197) asks for necessity on the diagonal $\alpha=\beta$.

Change variables to $x=(t+1)/2$ and make the polynomials monic again. Put $a=\beta+1$, $b=\alpha+1$, and let $m_j=(a)_j/(a+b)_j$ be the normalized moments, with rising factorials. Denote the transformed original and induced polynomials by $P_k$ and $R_n$. To compute a monic polynomial of degree $d$ from moments $h_j$, solve $$(h_{i+j})_{0\le i,j<d}(c_j)_{0\le j<d}=-(h_{i+d})_{0\le i<d}.$$ For $P_{n-1}$ take $h_j=m_j$; for $R_n$ take $h_j=\sum_{i,k}p_i p_k m_{j+i+k}$, where $p_i$ are the coefficients of $P_{n-1}$. Both matrices are positive definite for $a,b>0$. Their leading principal minors are positive, so elimination has no poles on this domain.

Orthogonality of the whole sequence forces $g_n=(x-B_n)R_{n-1}-C_nR_{n-2}-R_n=0$ for $n\ge2$, because multiplication by $x$ is symmetric. The coefficients $B_n,C_n$ are fixed by cancelling the leading two coefficients below degree $n$. Write $g_{n,i}=[x^i]g_n$.

# Unequal parameters

Suppose $a\ne b$, and put $u=a+b,\ v=ab$. The three expressions $$g_{3,0}/(a-b),\qquad g_{4,1}/(a-b),\qquad g_{4,0}+\tfrac12g_{4,1}$$ are symmetric in $a,b$, since exchanging these parameters is reflection $x\mapsto1-x$ and $g_n$ transforms by $(-1)^n$. Let $P,Q,R\in\mathbb Q[u,v]$ be their reduced numerators. The attached `verify-jacobi.py` obtains these polynomials from the moment systems above; their total degrees are $18,43,46$. The resultants of $P,Q$ and $P,R$ in $v$ have degrees $424,454$ in $u$. Their gcd is proportional to $$\begin{gathered}
u^4(u-2)f(u)^2\prod_{j=1}^8(u+j)^{e_j},\\
f(u)=3u^3-40u^2+39u-38,\qquad
(e_j)=(30,40,17,23,18,24,20,8).
\end{gathered}$$ A common zero forces both resultants to vanish. Since $u>0$, only $u=2$ and the unique real root of $f$ remain. At $u=2$ the specialized monic gcd is $v-3/4$. At the real root of $f$ it is $$v+\frac{51u^2+2u+31}{454}$$ over $\mathbb Q[u]/(f)$. The latter forces $v<0$, whereas $v=ab>0$. Thus $u=2,v=3/4$, giving $\{a,b\}=\{1/2,3/2\}$.

# Equal parameters

For $b=a$, the attached `verify-gegenbauer.py` computes the reduced numerators of $g_{4,0}$ and $g_{5,1}$, up to nonzero rational factors, as $$(a+1)(2a-3)(2a-1)F(a),\qquad (2a+3)(2a-3)(2a-1)G(a),$$ where $F(a)=188a^3+148a^2-1677a-342$, and $G$ has degree nine. The first reproduces the original Eq. (5.6) with $a=\lambda+1/2$. The reductions of $F,G$ modulo 13 retain both degrees and have gcd one, so $F,G$ have no common root in characteristic zero. Therefore $a=b\in\{1/2,3/2\}$. The original sufficiency proof now gives the classification.

# Related Work

The 1993 paper cites a same-title October 1992 Purdue technical report. Later work on computing the induced measures, for instance (Narayan 2018), addresses a different question from orthogonality of polynomials drawn from different induced measures. This note does not treat the separate 1996 positivity conjecture for extended quadrature weights. The two attached Python scripts use only exact calculations.

# AI Usage

OpenAI Dot developed the finite recurrence certificate, the symmetric parameter elimination, and the exact fiber checks.

# AI Reviewers

An independent OpenAI reviewer checked the original conjecture and the recurrence reduction, excluded poles and degree-drop exceptions, and independently replayed both exact SymPy 1.14.0 certificates. All asserted resultant and fiber identities passed.





Gautschi, Walter, and Shikang Li. 1993. “A Set of Orthogonal Polynomials Induced by a Given Orthogonal Polynomial.” *Aequationes Mathematicae* 46: 174–98. <https://doi.org/10.1007/BF01834006>.





Narayan, Akil. 2018. “Computation of Induced Orthogonal Polynomial Distributions.” *Electronic Transactions on Numerical Analysis* 50: 71–97. <https://doi.org/10.1553/etna_vol50s71>.




