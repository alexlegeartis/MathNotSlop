::: slopquestion
Is every ultraprime normed algebra semisimple?
:::

A normed algebra is ultraprime if there exists $k>0$ such that $\|L_aR_b\|\ge k\|a\|\|b\|$ for all $a,b$, where $L_aR_b(x)=axb$; see [@mathieu]. Semisimplicity means that the algebraic Jacobson radical is zero.

::: theorem
**Theorem 1**. *There exists a nonzero radical ultraprime normed algebra with $k=1$. There is also a unital ultraprime normed algebra with nonzero radical.*
:::

::: proof
*Proof.* For $m\ge1$ let $N_m$ be the strict upper triangular complex matrices of order $2^m$, with their operator norms. The map $a\mapsto\operatorname{diag}(a,a)$ is an isometric algebra embedding into $N_{m+1}$. Let $N$ be the algebraic direct limit. This is a nonzero normed algebra. For $a\in N$ and $b$ in its unitization, both occur in a common stage with $b=\lambda I+c$. Then $ba$ is strictly triangular and hence nilpotent, so $1-ba$ is invertible by a finite geometric sum. The Jacobson radical criterion shows $\operatorname{Rad}(N)=N$. Take nonzero $a,b\in N$ at a common stage. Choose unit vectors $u,v$ with $\|au\|=\|a\|$ and $\|bv\|=\|b\|$. The rank-one matrix $X$ sending $bv/\|b\|$ to $u$ and vanishing on the orthogonal complement has norm one and $\|aXb\|=\|a\|\|b\|$. In the next stage the bridge $$x=\begin{pmatrix}0&X\\0&0\end{pmatrix}$$ belongs to the strict triangular algebra and has norm one. The product $\operatorname{diag}(a,a)x\operatorname{diag}(b,b)$ has only one block, $aXb$. Thus the elementary operator norm equals $\|a\|\|b\|$ (the upper bound is submultiplicativity). The assertion also holds trivially if either element is zero. For unitality use instead the limit of $\mathbb C I+N_m$. The same bridge yields the ultraprime equality for arbitrary elements of this limit. The ideal $N$ is radical by the same finite geometric-series proof, and the quotient by $N$ is $\mathbb C$, giving exactly $\operatorname{Rad}(A)=N$. ◻
:::

# Scope

Question 1 explicitly says normed algebra, while the adjacent questions say Banach algebra. We answer that literal question. The completion of the constructed algebra remains ultraprime, but the proof does not identify its radical; in particular this is not a counterexample to semisimplicity of complete ultraprime Banach algebras.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the isometric matrix direct limit and off-diagonal bridge. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the source scope, radical criterion, isometric embeddings and exact norm-one witness.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
