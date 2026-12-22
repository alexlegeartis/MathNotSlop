# Original question

At the 1989 NSF–CBMS conference on singular integral operators, Michael Wilson asked whether the following estimate holds; Derrick recorded it as Problem 19 in 1993 (Derrick 1993, 28). Given $\alpha>0$, let $\mathcal R$ be a family of double dyadic rectangles, and let $V\geq0$ satisfy $$\int_R V\leq |R|\qquad(R\in\mathcal R).$$

> “Does there exist a $C_\alpha<\infty$ so that the following is true:” for the above tests, given $$g=\left(\sum_{R\in\mathcal R}\lambda_R\chi_R\right)^\alpha,\quad \lambda_R\geq0,
> \qquad \int gV\leq C_\alpha\int g\,?$$ *Wilson, in Derrick, Problem 19, p. 28 (Derrick 1993).*

The original problem notes that dyadic cubes instead of rectangles admit constant $1$. The tests on $V$ here concern only the rectangles in $\mathcal R$.

# The sharp constant



**Theorem 1**. *For plane dyadic rectangles of overlap at most $M$ almost everywhere, where $M\geq1$ is an integer, the best constant in Wilson’s inequality is $M^{|\alpha-1|}$. Consequently, without an overlap bound the estimate holds only at $\alpha=1$, with best constant $1$.*





*Proof.* Put $K=\sum_R\lambda_R^\alpha \mathbf 1_R$. If $\alpha\geq1$, then $K\leq F^\alpha\leq M^{\alpha-1}K$ by convexity and the superadditivity of the power. If $0<\alpha\leq1$, then $F^\alpha\leq K\leq M^{1-\alpha}F^\alpha$ by the reverse inequalities. In both cases the desired upper bound follows from $\int KV\leq\int K$, which is the sum of the testing conditions with coefficients $\lambda_R^\alpha$. For countable families the bound also follows by monotone convergence from finite truncations. The cases $M=1$ or $\alpha=1$ have sharpness by a single rectangle with $V=1$ on it.

For $\alpha>1$ and fixed $M\geq2$, let $L$ be a positive integer and $N=(M-1)L$. Take $$R_r=[0,2^{-r})\times[0,2^{-(N-r)}),
 \qquad r=0,L,\ldots,N.$$ Use coefficients $1$. All rectangles have area $A=2^{-N}$. Their common intersection has area $A^2$; take $V=A^{-1}$ there and zero elsewhere. Every testing average is exactly $1$ and $\int F^\alpha V=M^\alpha A$. Any two distinct rectangles intersect in area at most $A2^{-L}$. Hence $\{F\geq2\}$ has area at most $\binom M2 A2^{-L}$, and $$\int F^\alpha=\int F+O_{M,\alpha}(A2^{-L})
               =MA+O_{M,\alpha}(A2^{-L}).$$ The ratio tends to $M^{\alpha-1}$ as $L\to\infty$.

For $0<\alpha<1$ and fixed $M\geq2$, let $N=M-1$ and $q=2^L$, with $L$ a positive integer. Work on $[0,1)^2$ in base $q$. At each shape $r=0,\ldots,N$, partition the square into rectangles with side lengths $q^{-r}$ and $q^{-(N-r)}$. These are dyadic rectangles since $q$ is a power of two. Use half-open cells and write $x_i,y_i$ for the corresponding digits. The shape-$r$ rectangle of a point specifies the first $r$ digits of $x$ and the first $N-r$ digits of $y$. Select it when the sum $p_r$ of those digits is nonzero modulo $q$. The selected fraction at each shape is $1-1/q$. All selected rectangles have area $A=q^{-N}$.

Every selected rectangle has a private square of side $A$. Indeed, fix a selected shape-$r$ rectangle and keep its specified digits. The successive digit-sum differences are $$p_{s+1}-p_s=x_{s+1}-y_{N-s}\pmod q,\qquad 0\leq s<N.$$ One digit in every difference is fixed and one is free: when $s<r$ the $x$-digit is fixed, and when $s\geq r$ the $y$-digit is fixed. The free digits in these $N$ equations are distinct. Thus we can prescribe all the differences so that $p_r$ retains its fixed nonzero value and $p_s=0$ for every other $s$. The resulting complete specification of both first $N$ digits gives a square of side $A$ contained only in the given selected rectangle. The private squares for different selected rectangles are disjoint.

Use coefficients $1$ and take $V=A^{-1}$ on the union of the private squares, zero elsewhere. Each selected rectangle contains precisely its own private square and receives mass $A$. Since $F=1$ on those squares, $$\int F^\alpha V=\int F=M(1-1/q),\qquad
 \int F^\alpha\leq \bigl(M(1-1/q)\bigr)^\alpha$$ by Jensen on the unit square. Sending $q\to\infty$ gives the lower bound $M^{1-\alpha}$. In these examples all testing averages are exactly $1$. The two lower constructions and the upper bound give the stated best constant, and sending $M\to\infty$ resolves Wilson’s unrestricted question. ◻



# Related Work

Bi-parameter Carleson embedding has other counterexamples based on dyadic rectangles, including the distinction between box and Carleson conditions (Holmes, Psaromiligkos, and Volberg 2019; Mozolyako, Psaromiligkos, and Volberg 2019). Those conditions differ from Wilson’s tests on the selected rectangles. The result here concerns the optimal effect of the overlap on Wilson’s inequality.

# AI Usage

OpenAI Dot developed the proof, including the private-square construction via digit sums and the matching upper and lower bounds for the overlap-dependent constant.

# AI Reviewers

A separate OpenAI Dot graph research agent independently checked the original question, the digit-sum construction, and sharpness for every exponent and overlap bound.





Derrick, William R. 1993. “Open Problems in Singular Integral Theory.” *Journal of Integral Equations and Applications* 5 (1): 23–28. <https://doi.org/10.1216/jiea/1181075725>.





Holmes, Irina, Georgios Psaromiligkos, and Alexander Volberg. 2019. “A Comparison of Box and Carleson Conditions on Bi-Trees.” <https://arxiv.org/abs/1903.02478>.





Mozolyako, Pavel, Georgios Psaromiligkos, and Alexander Volberg. 2019. “Counterexamples for Bi-Parameter Carleson Embedding.” <https://arxiv.org/abs/1906.11145>.




