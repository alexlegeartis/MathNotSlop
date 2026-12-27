::: slopquestion
Can indifference and commutativity coexist for every separable mixed state?
:::

# A square of prescribed marginals

A theory assigns to each density matrix $\rho$ and unitary $U$ a column-stochastic matrix carrying $\operatorname{diag}\rho$ to $\operatorname{diag}(U\rho U^*)$. Indifference requires local operations to preserve the other basis coordinate. Commutativity for local unitaries requires equality of their two composed stochastic matrices, evaluated at the corresponding current density matrices.

Let $F$ be the Fourier matrix on $\mathbb Z/d\mathbb Z$, $d\ge2$, and take $$\rho=\frac1d\sum_j |j\rangle\langle j|\otimes
 F|j\rangle\langle j|F^*,\qquad U_A=F\otimes I,\quad U_B=I\otimes F^*.$$ This is a separable mixture of $d$ orthogonal product vectors. Initial coordinates are $(a,b)$, final coordinates $(c,e)$. The four diagonal laws are $$\begin{array}{c|c}
\text{state}&\text{basis law}\\\hline
\rho&(a,b)\text{ uniform}\\
U_A\rho U_A^*&(c,b)\text{ uniform}\\
U_B\rho U_B^*&(a,e)\text{ uniform on }a=e\\
U_AU_B\rho U_B^*U_A^*&(c,e)\text{ uniform}.
\end{array}$$ Uniform without qualifier means independent uniform coordinates. These facts follow from $|F_{ij}|^2=1/d$.

# The obstruction

In the $B$-first order the intermediate law forces $e=a$ almost surely. By the stipulated Markov composition, the subsequent $A$ coordinate depends only on $(a,e)=(a,a)$, not on the old $b$. The final uniform law forces it uniform conditional on $a$. Thus the only possible endpoint law is $$Q(a,b,c,e)=d^{-3}\mathbf1_{\{e=a\}}.$$ In the $A$-first order the law has the factorization $$P(a,b,c,e)=d^{-2}u(c\mid a,b)v(e\mid c,b).$$ Consequently $a,e$ are independent conditional on $(b,c)$, whose marginal is uniform. Under $Q$, conditional on $(b,c)$ they are equal uniform variables, not independent. Hence $P\ne Q$. Equality of the composed stochastic matrices would imply equality of these endpoint laws, a contradiction. For $d=2$, $F$ is the real Hadamard matrix.

# Exact discrepancy

Put $h=1/\sqrt d$, $k=\lfloor\sqrt d\rfloor$ and $$M_d=k/d+(1-k/\sqrt d)^2.$$ For two probability vectors $p,q$, their product's overlap with the uniform diagonal law is $\sum_i\min(p_iq_i,1/d)$. Set $x_i=\sqrt{p_iq_i}$, so $\sum x_i\le1$ by Cauchy--Schwarz. Capping $x_i$ at $h$ leaves the objective unchanged. Increase capped coordinates to have sum one, then transfer mass between any two interior coordinates toward the larger until one is zero or one reaches the cap. This increases the sum of squares. Thus the maximum is $M_d$, attained by $p=q=x$ with $k$ coordinates $h$ and one possible remainder. Applying this bound for each $(b,c)$ gives $\operatorname{TV}(P,Q)\ge1-M_d>0$.

The bound is attained simultaneously with all prescribed marginals. With cyclic indices and a maximizing vector $x$, take $$u(c\mid a,b)=x_{a-b-c},\qquad v(e\mid c,b)=x_{e-b-c}.$$ Each kernel is normalized; summing over $a$ gives the uniform intermediate law, and averaging over $b$ gives the uniform final law. Each conditional overlap is $M_d$. For the opposite route set $e=a$ and then draw $c$ uniformly. All four assignments are at distinct state/unitary pairs. Elsewhere extend by the usual block-resampling rule: in each minimal reducing block of a unitary, resample from the normalized output diagonal (or use identity if its mass is zero). The mass of each block is preserved. This gives an indifferent theory realizing the discrepancy, with no global commutativity assumed. The discrepancy for $d=2$ is $\sqrt2-1$; it tends to one as $d\to\infty$.

# Related work and scope {#related-work-and-scope .unnumbered}

Aaronson [@aaronson] already proved the incompatibility for an entangled pure input and provided a product-state affirmative construction. Our state is separable but not product. An enlarged hidden state retaining a preparation label is not ruled out; it is not the fixed-basis stochastic-matrix theory in the question. No claim is made about Bell nonlocality or the separate robustness conjecture.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the separable Fourier-mixture counterexample, its conditional-independence proof and the sharp overlap bound, and drafted the note. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the original axioms, all four marginals, and attainment of the sharp discrepancy.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
