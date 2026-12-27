::: slopquestion
Find a recurrence for the rising diagonal sums $a_n$ of the fibonomial triangle. Prove that $(a_n/a_{n-1})/(a_{n-4}/a_{n-5})\to\varphi$.
:::

Put $\varphi=(1+\sqrt5)/2$, $\beta=-1/\varphi$, $q=\beta/\varphi=-\varphi^{-2}$, and recursively define the Fibonacci numbers by $F_0=0$, $F_1=1$. The fibonomial coefficients are the quotients of Fibonacci factorials. Write $$D_n(z)=\sum_{k=0}^{\lfloor n/2\rfloor}c_{n,k}z^k,\qquad
c_{n,k}=\binom{n-k}{k}_F,\qquad a_n=D_n(1).$$ Using Binet's formula gives $$c_{n,k}=\varphi^{k(n-2k)}
\frac{(q;q)_{n-k}}{(q;q)_k(q;q)_{n-2k}},\qquad
(q;q)_m=\prod_{j=1}^m(1-q^j).$$ The usual Gaussian binomial identity, after this substitution, yields $$D_n(z)=D_{n-1}(\varphi z)+z\beta^{n-2}D_{n-2}(\varphi^2z),\qquad D_0=D_1=1.$$ (The fibonomial Pascal rule also follows from $F_m=\varphi^kF_{m-k}+\beta^{m-k}F_k$.) This polynomial recurrence alone uses a growing number of evaluation points. The next step removes that growth.

# Fixed-dimensional recurrence

Store the sixteen values $$M_{n,r,s}=D_n(\varphi^r q^s),\qquad 0\le r,s\le3.$$ At fixed $n,r$, suppress those two indices, and set $Q=q^n$, $A=\varphi^{n-2}$, $t=\varphi^r$. For every integer $s$ the following relation holds: $$\begin{aligned}
&A t q^{s+1}\left(M_{s+3}-Q(1+q^{-1})M_{s+1}+Q^2q^{-1}M_{s-1}\right)\notag\\
&\qquad=-M_{s+2}+(1+qQ)M_{s+1}-qQ M_s. \label{rel}
\end{aligned}$$ Indeed, for $n\ge1$ and $z=q^k$ the ratio of successive coefficients is $$R(z)=\frac{c_{n,k+1}}{c_{n,k}}
=A\frac{(z^2-Q)(z^2-Q/q)}{z(z-Q)(1-qz)}.$$ The denominator is nonzero for $0\le k\le\lfloor n/2\rfloor$, and the numerator vanishes at the final index. Define $g(z)=z^s(1-z)(z-qQ)$. Since $g(1)=0$, reindexing the finite sum gives $$\sum_k c_{n,k}t^k\{tR(q^k)g(q^{k+1})-g(q^k)\}=0.$$ Substitution and expansion give the displayed moment relation. This also applies to negative $s$, since $q^k\ne0$. At $n=0$, all moments equal one and the displayed moment relation holds directly.

The coefficient of $M_{s-1}$ in the displayed moment relation is nonzero. Thus the cases $s=0$ and $s=-1$, in that order, determine $M_{-1},M_{-2}$ from the stored four values. Denote the resulting evaluations by $E(n,r,s)$ for $0\le r\le3$, $-2\le s\le3$. For $r=4,5$ use $$D_n(\varphi^r q^s)=D_n(\varphi^{r-4}q^{s-2})$$ because $\varphi^4=q^{-2}$. The recurrence is then $$M_{n,r,s}=E(n-1,r+1,s)+\varphi^r q^s\beta^{n-2}E(n-2,r+2,s)
 \quad(0\le r,s\le3),$$ with initial moments all one at times $0,1$. This explicit 32-dimensional linear state evolution over $\mathbb Q(\sqrt5)$ outputs $a_n=M_{n,0,0}$ with a bounded number of field operations per term, not bit operations.

One can also eliminate the state to obtain a scalar linear recurrence of order at most 32, with coefficients rational in $\varphi^n$ separately for each parity. Indeed, the recurrence specifies a matrix $T(X,e)$ such that $V_{n+1}=T(\varphi^n,(-1)^n)V_n$ for $V_n=(M_n,M_{n-1})$. Let $R_0$ select the output coordinate, and define rows over $\mathbb Q(\sqrt5)(X)$ by $$R_j=R_0T(\varphi^{j-1}X,(-1)^{j-1}e)\cdots T(X,e),\qquad j=1,\ldots,32 .$$ For each parity $e$ find the first dependent row $R_d$ and express it as $\sum_{j<d}\lambda_j(X)R_j$ by ordinary exact linear elimination. This is a fixed finite procedure specifying the coefficients, and implies $$a_{n+d}=\sum_{j<d}\lambda_j(\varphi^n)a_{n+j}$$ for that parity and all sufficiently large $n$ (only finitely many denominator roots can be encountered). The explicit state version covers every index without denominator exceptions.

# Asymptotics and the ratio

Set $P=(q;q)_\infty>0$. The finite products are bounded above and below by positive constants, and $(q;q)_m=P(1+O(|q|^{m+1}))$. Completing the square gives $$\varphi^{-n^2/8}a_n
=\sum_{k=0}^{\lfloor n/2\rfloor}\varphi^{-2(k-n/4)^2}
\frac{(q;q)_{n-k}}{(q;q)_k(q;q)_{n-2k}}.$$ For $n/8\le k\le3n/8$, all three factorial indices are at least $n/8$. The quotient is uniformly $P^{-1}+O(|q|^{n/8})$. The sum of the Gaussian weights is uniformly bounded in $n$. Outside that window, the remaining Gaussian tails, including extension to all integer $k$, are $O(e^{-cn^2})$ for some $c>0$. Consequently $$a_n=\varphi^{n^2/8}\left(C_r+O(|q|^{n/8})\right),\qquad
 C_r=P^{-1}\sum_{j\in\mathbb Z}\varphi^{-2(j-r/4)^2}>0,\quad r=n\bmod4 .$$ Kotesovec recorded these four constants in OEIS A181926 in 2015 [@oeis]. The four-phase factors cancel in the requested ratio; also $n^2-(n-1)^2-(n-4)^2+(n-5)^2=8$. Thus the ratio tends to $\varphi$, with error $O(|q|^{n/8})$.

Finally, suppose a nonzero polynomial-coefficient recurrence $\sum_{j=0}^d p_j(n)a_{n+j}=0$ holds, where $p_d$ is nonzero. Divide by $p_d(n)a_{n+d}$. For $j<d$, the asymptotic implies $a_{n+j}/a_{n+d}=O(\varphi^{-(d-j)n/4})$, while each coefficient ratio grows at most polynomially. The divided left side tends to one, a contradiction. In particular these sums are not P-recursive.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the fixed-state recurrence and asymptotic proof, and checked the original questions and the OEIS formula. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the original question statements, finite moment telescoping, parity-dependent state evolution and the uniform Gaussian-tail asymptotics.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
