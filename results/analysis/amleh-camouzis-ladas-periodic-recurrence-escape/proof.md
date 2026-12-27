::: slopquestion
If $(\alpha_n)$ is positive and periodic, are all positive solutions of $x_{n+1}=\alpha_n/[(1+x_n)x_{n-1}]$ bounded?
:::

For seven-periodic coefficients $\alpha_0,\dots,\alpha_6>0$, set $$A=\frac{\alpha_5\alpha_1\alpha_2}{\alpha_3\alpha_0},\quad
 B=\frac{\alpha_6\alpha_3}{\alpha_4\alpha_5\alpha_1}.$$ If $A,B>1$, every sufficiently large positive initial pair escapes: for constants $P,Q>0$, $$x_{7k-1}\sim PA^k,\qquad x_{7k}\sim QB^k.$$

# Analytic return

Put $p=1/x_{-1}$ and $q=1/x_0$. Write successive coordinates as $x_j=C_jp^{e_j}q^{f_j}U_j$, where $U_j$ is a real analytic unit at $(0,0)$ of value one. The exact factorization is encoded by $$\begin{array}{c|c|c}
 j&(e_j,f_j)&C_j\\ \hline
 -1&(-1,0)&1\\0&(0,-1)&1\\
 1&(1,1)&\alpha_0\\2&(0,1)&\alpha_1\\
 3&(-1,-1)&\alpha_2/\alpha_0\\
 4&(1,0)&\alpha_3\alpha_0/(\alpha_1\alpha_2)\\
 5&(1,1)&\alpha_4\alpha_0/\alpha_2\\
 6&(-1,0)&A\\7&(0,-1)&B
\end{array}$$ Start with $x_1=\alpha_0 pq/(1+q)$. For $j=1,2,4,5$, the monomial tends to zero and $1+x_j$ is an analytic unit of value one. For $j=3,6$, factor $1+x_j=x_j(1+1/x_j)$, where the parenthetic term is such a unit. Substitution in the recurrence gives the table, with all units analytic jointly near zero. Therefore the reciprocal return is $$\Phi(p,q)=(pV_1(p,q)/A,qV_2(p,q)/B),\quad V_i(0,0)=1.$$ If $A,B>1$, choose $\theta\in(\max(A^{-1},B^{-1}),1)$. In a sufficiently small positive box both multipliers are positive and at most $\theta$. Iteration stays in the box and converges geometrically to zero. Since $\log V_i(p,q)=O(p+q)$, the series of log factors along the orbit converge absolutely. Thus $p_kA^k$ and $q_kB^k$ have positive finite limits, proving the asymptotics. Each intermediate phase follows from the same table. In particular the liminf of the full trajectory is zero and the limsup infinity.

# A concrete pair

Take $\alpha=(1,1,1,1,1,2,6)$, so $A=2,B=3$. For $u_n=\log x_n$ the exact update is $$u_{n+1}=\log\alpha_n-u_{n-1}-u_n^+
 -\log(1+e^{-|u_n|}).$$ Starting from $a=u_{-1},b=u_0\ge R$, omit the final small term. The seven affine-phase outputs are $$-a-b,\ -b,\ a+b,\ -a,\ -a-b,\
 a+\log2,\ b+\log3.$$ All have modulus at least $R$. If the exact errors at the previous steps are at most one, the Lipschitz positive-part function bounds the next error by the sum of the preceding two errors plus $e^{1-R}$; starting at zero, the coefficients are $1,2,4,7,12,20,33$. For $R=\log1000$, $33e/1000<1/4<(\log2)/2$, so this proves the required error bound inductively. Both log coordinates increase by at least $1/4$ per block, and subsequent errors are bounded by $33e^{1-R-k/4}$. Summing these errors yields the stated geometric asymptotics for every $x_{-1},x_0\ge1000$. No iteration simulation is required.

More generally, composing seven-step returns gives period $7m$ coefficients with escape whenever the product of their $A$'s and the product of their $B$'s exceed one. Small perturbations of a repeated integer example preserve both inequalities and can make the minimal period exactly $7m$.

# A rational-invariant obstruction

If $\log A/\log B$ is irrational, the return cannot preserve a nonconstant meromorphic germ at the reciprocal corner. Indeed assign $p^i q^j$ weight $i\log A+j\log B$. Each nonzero analytic series has a unique lowest-weight monomial. Composition by $\Phi$ preserves its exponent and multiplies its coefficient by $A^{-i}B^{-j}$. For an invariant quotient $P_1/Q_1$, equality $P_1(\Phi)Q_1=P_1Q_1(\Phi)$ forces the lowest exponents to coincide. Subtract their leading-coefficient ratio from the quotient; a nonzero remaining numerator would have strictly higher minimum weight, contradicting the same argument. Hence the quotient is constant. Applied to $A=2,B=3$, this excludes rational first integrals of the seven-step return. It is not a classification of arbitrary invariant functions in the source's separate question. Fixed-point multiplier obstructions of this kind are classical; the explicit reciprocal return is the mechanism specific to this recurrence.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent discovered the reciprocal corner and seven-phase escape mechanism and derived the explicit error bound. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot checked the original recurrence, analytic unit factors, contraction proof and explicit log-coordinate inequalities.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
