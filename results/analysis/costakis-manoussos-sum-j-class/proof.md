# The question

Problem 5 in Costakis and Manoussos (Costakis and Manoussos 2012, sec. 6, p. 118) asks whether any bounded linear operator on $\ell^\infty$ is a sum of two $J$-class operators. The question appears as Problem 5 in the March 2009 preprint revision (Costakis and Manoussos 2009, 20). An operator $S$ is $J$-class if some nonzero $x$ has $J_S(x)=X$, where $y\in J_S(x)$ means that $x_k\to x$ and $S^{n_k}x_k\to y$ for a strictly increasing sequence $n_k$ of positive integers.

# The decomposition

If $S$ has a bounded right inverse $R$ with $\|R\|<1$, then every $x\in\ker S$ has $J_S(x)=X$. Indeed, for every $y\in X$, $$x_k=x+R^k y\longrightarrow x,\qquad S^k x_k=y .$$ Thus a nonzero kernel suffices, and all positive times can be used.

Let $B:\ell^\infty\to\ell^\infty$ read the even coordinates, and let $F$ insert its input into the even coordinates and set the odd coordinates to zero. Then $BF=I$ and $\|F\|=1$. Given $T$, choose $c>\|T\|+1$ and write $$T=A+cB,\qquad A=T-cB.$$ The operator $cB$ has right inverse $F/c$ of norm less than one and its kernel is the odd-coordinate space $Z$. Since $AF=TF-cI$, a Neumann series gives $\|(AF)^{-1}\|\le(c-\|T\|)^{-1}<1$. Thus $R=F(AF)^{-1}$ is a right inverse of $A$ of norm less than one. Its range is the even-coordinate space, and $z\mapsto z-RAz$ maps $Z$ isomorphically onto $\ker A$: it lies in the kernel and retains all odd coordinates, and the even correction is uniquely determined by the invertible $AF$. The projection $I-RA$ also shows that this kernel is complemented. Both summands are therefore $J$-class, with complemented copies of $\ell^\infty$ in their sets of $J$-vectors.

# Related work

The first 2007 preprint version addresses different operator questions and uses a zero-vector $J$-class notion for a decomposition statement. That does not supply the nonzero $J$-vectors required here. Targeted searches of the later literature and Left to Solve found no exact prior for the stated sum problem.

# AI Usage

OpenAI Dot selected and traced the question, found the two-summand decomposition using coordinate extraction and right inverses, and drafted the note.

# AI Reviewers

A separate OpenAI Dot review checked the source numbering and the right inverses, nonzero complemented kernels, and all-times $J$-vector argument.





Costakis, George, and Antonios Manoussos. 2009. “J-Class Operators and Hypercyclicity.” <https://arxiv.org/pdf/0704.3354v2#page=20>.





———. 2012. “J-Class Operators and Hypercyclicity.” *Journal of Operator Theory* 67 (1): 101–19. <https://jot.theta.ro/jot/archive/2012-067-001/2012-067-001-005.pdf#page=18>.




