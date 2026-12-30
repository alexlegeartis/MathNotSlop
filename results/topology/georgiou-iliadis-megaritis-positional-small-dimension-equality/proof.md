# Equality of two relative small inductive dimensions (2008)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

The relative small inductive dimensions $p_1\text{-}\mathrm{ind}$ and $\mathrm{pos}_1\text{-}\mathrm{ind}$ coincide for every subset of every $T_0$-space. This answers the strict-inequality question posed by Georgiou, Iliadis and Megaritis in 2008. For a finite marked subset of an Alexandroff $T_0$-space, their common value is the clique number minus one of the graph joining pairs that have a common upper bound.

## Original question
Georgiou, Iliadis and Megaritis [Georgiou, Iliadis and Megaritis (2009)](https://topology.nipissingu.ca/tp/reprints/v33/tp33021.pdf#page=6), in a paper electronically published on 4 December 2008, ask on p. 289 whether there exist a $T_0$-space $X$ and a subset $Q\subseteq X$ such that
$$
 p_1\text{-}\mathrm{ind}(Q,X)<\mathrm{pos}_1\text{-}\mathrm{ind}(Q,X).
$$
We show that this is impossible.

We recall Definition 1.2 and Remark 1 of [Georgiou, Iliadis and Megaritis (2009)](https://topology.nipissingu.ca/tp/reprints/v33/tp33021.pdf#page=6). A $p$-base for $Q$ in $X$ is a family $\mathcal B$ of open subsets of $X$, containing $X,\varnothing$, whose traces on $Q$ form a base of the subspace topology. It is a $\mathrm{pos}$-base if, in addition, for each $x\in Q$ and open neighborhood $O$ of $x$ in $X$, some $B\in\mathcal B$ satisfies $x\in B\subseteq O$. For open $B$ put $\partial_X B=\overline B^{\,X}\setminus B$.

Write $p(Q)=p_1\text{-}\mathrm{ind}(Q,X)$ and $r(Q)=\mathrm{pos}_1\text{-}\mathrm{ind}(Q,X)$, keeping $X$ fixed. These take values $-1$, ordinals or $\infty$, with $-1$ exactly for $Q=\varnothing$. For an ordinal $\alpha$, $p(Q)\le\alpha$ if and only if a $p$-base $\mathcal B$ for $Q$ exists with $p(Q\cap\partial_X B)<\alpha$ for every $B\in\mathcal B$. The definition of $r$ uses $\mathrm{pos}$-bases and the same recursion with $r$ in place of $p$. In both cases the ambient space remains $X$ at every recursive step.

## Equality by refinement
**Theorem.**
For every $T_0$-space $X$ and every $Q\subseteq X$, $p(Q)=r(Q)$.

**Proof.**
Proposition 2.2 of [Georgiou, Iliadis and Megaritis (2009)](https://topology.nipissingu.ca/tp/reprints/v33/tp33021.pdf#page=6) gives $p(Q)\le r(Q)$, and Proposition 3.1(b) gives monotonicity of $r$ in $Q$.

The key observation is that if $B,O$ are open in $X$ and $Q\cap B\subseteq Q\cap O$, then $V=B\cap O$ has $Q\cap V=Q\cap B$ and
$$
 Q\cap\partial_X V\subseteq Q\cap\partial_X B.
$$
Indeed, if $y\in Q\cap\partial_X V$, then $y\in\overline V^{\,X}\subseteq\overline B^{\,X}$. If $y$ belonged to $B$, it would also belong to $O$ and hence to $V$, contrary to being a boundary point of the open set $V$.

We prove the reverse inequality by transfinite induction on $p(Q)$, simultaneously for all marked subsets. For $p(Q)=-1$ both values are $-1$, and if $p(Q)=\infty$ the known inequality forces equality. Suppose $p(Q)=\alpha$ is an ordinal and equality holds for all subsets whose $p$-value is less than $\alpha$. Choose a $p$-base $\mathcal B$ witnessing $p(Q)\le\alpha$. Form the family
$$
 \mathcal L=\{X,\varnothing\}\cup
 \{B\cap O:B\in\mathcal B,\ O\text{ open in }X,\ Q\cap B\subseteq Q\cap O\}.
$$
It is a $\mathrm{pos}$-base: given $x\in Q\cap O$, the trace-base property supplies $B\in\mathcal B$ with $x\in Q\cap B\subseteq Q\cap O$. Then $x\in B\cap O\subseteq O$. This also ensures that the traces of $\mathcal L$ form a subspace base.

The boundary traces of $X$ and $\varnothing$ are empty. For the other members $V=B\cap O$ of $\mathcal L$, monotonicity, the observation above and the induction hypothesis yield
$$
 r(Q\cap\partial_X V)\le r(Q\cap\partial_X B)
 =p(Q\cap\partial_X B)<\alpha.
$$
Thus $\mathcal L$ witnesses $r(Q)\le\alpha$. This induction includes zero and limit ordinals and proves the equality.
∎
No separation property is used in the refinement itself. This result is specific to the fixed-ambient recursion: Example 2.5 in [Georgiou, Iliadis and Megaritis (2009)](https://topology.nipissingu.ca/tp/reprints/v33/tp33021.pdf#page=6) rules out the analogous equality for index zero.

## A clique formula for finite marked subsets
Use the specialization order on a $T_0$ Alexandroff space, with open sets upward closed. For a finite $Q\subseteq X$, let $G_X[Q]$ be the simple graph with vertex set $Q$ in which distinct $x,y$ are adjacent if some $z\in X$ satisfies $x\le z$ and $y\le z$. Denote its clique number by $\omega(G_X[Q])$, with value zero for an empty vertex set.
**Theorem.**
If $X$ is an Alexandroff $T_0$-space and $Q\subseteq X$ is finite, then
$$
 p_1\text{-}\mathrm{ind}(Q,X)=
 \mathrm{pos}_1\text{-}\mathrm{ind}(Q,X)=\omega(G_X[Q])-1.
$$

**Proof.**
For $x\in X$ the smallest open neighborhood is $U_x=\uparrow x$. Any $\mathrm{pos}$-base for $R\subseteq Q$ must contain $U_x$ for every $x\in R$, by applying the neighborhood property to $U_x$ itself. Conversely these neighborhoods together with $X,\varnothing$ form a $\mathrm{pos}$-base. For $R\ne\varnothing$ and every ordinal $\alpha$ it follows that
$$
 r(R)\le\alpha\quad\Longleftrightarrow\quad
 r(R_x)<\alpha\text{ for every }x\in R,\qquad
 R_x=R\cap\partial_X U_x.
$$
Because $\overline{U_x}^{\,X}=\downarrow\uparrow x$,
$$
 R_x=\{y\in R:\exists z\in X,\ x\le z,\ y\le z,\ x\nleq y\}.
$$
In particular $x\notin R_x$.

Induct on $|R|$ to prove the formula for $r(R)$. The empty case is immediate. Otherwise put $k=\omega(G_X[R])\ge1$. Every clique in $G_X[R_x]$ extends to a clique in $G_X[R]$ by adjoining $x$, so $\omega(G_X[R_x])\le k-1$. Induction yields $r(R_x)\le k-2$ for every $x$ (when $k=1$ all $R_x$ are empty). Thus $r(R)\le k-1$.

Conversely, choose a clique $C$ of size $k$ and a maximal element $x$ of the specialization order restricted to $C$. Every $y\in C\setminus\{x\}$ shares an upper bound with $x$ and satisfies $x\nleq y$. Hence $C\setminus\{x\}\subseteq R_x$, which gives $\omega(G_X[R_x])\ge k-1$. Induction gives $r(R_x)\ge k-2$. If $k\ge2$ the recursive equivalence excludes $r(R)\le k-2$; if $k=1$, $R\ne\varnothing$ implies $r(R)\ge0$. This proves the formula for $r$, and the first theorem gives it for $p$.
∎

Every finite simple graph $H=(V,E)$ occurs in this formula. Let $Q=V$ be an antichain, adjoin one maximal element for each edge $e\in E$, and impose $v<e$ exactly when $v$ is an endpoint of $e$. The resulting poset has height at most two and $G_X[Q]=H$. In particular $\mathrm{ind}(Q)=0$ for nonempty $Q$, while the common relative dimension can be arbitrarily large. This extends the pattern in Example 2.6 of [Georgiou, Iliadis and Megaritis (2009)](https://topology.nipissingu.ca/tp/reprints/v33/tp33021.pdf#page=6).

## Related work and scope
The earlier finite relative small inductive dimension $\mathrm{pos}_1\text{-}\mathrm{ind}$ is due to Tkachuk [Tkachuk (1981)](https://zbmath.org/?q=an%3A0472.54024) and [Tkachuk (1982)](https://www.mathnet.ru/eng/vmumm3559); the transfinite positional dimensions were introduced by Iliadis Iliadis (2005). The original paper gives the comparison $p_1\text{-}\mathrm{ind}\le\mathrm{pos}_1\text{-}\mathrm{ind}$ and equality in the hereditarily normal case (Corollary 2.8). Our refinement argument removes that hypothesis. We have not consulted the full 2005 monograph or 1981 paper. Chigogidze's relative dimensions [Chigogidze (1977)](https://dml.cz/handle/10338.dmlcz/105807) (Definition 1.1, p. 625) use zero-set and cozero-set traces in completely regular spaces, rather than the two positional bases in arbitrary $T_0$-spaces.

The later class-constrained dimensions of Georgiou, Iliadis and Megaritis [Georgiou, Iliadis and Megaritis (2010)](https://topology.nipissingu.ca/tp/reprints/v36/tp36022.pdf), their large inductive positional dimensions [Georgiou, Iliadis and Megaritis (2011)](https://doi.org/10.1016/j.topol.2011.06.045), and the fixed-base triple invariants of Georgiou and Megaritis [Georgiou and Megaritis (2013)](https://dergipark.org.tr/en/download/article-file/182499) are distinct. The 2013 paper's Example 2.1 reprised the finite three-point example. The description of the ordinary small inductive dimension using minimal open neighborhoods in [Georgiou, Megaritis and Moshokoa (2014)](https://doi.org/10.1016/j.topol.2014.02.014) is an antecedent of the finite recurrence above; the ordinary dimension has a different ambient recursion. See also the survey [Georgiou, Hattori, Megaritis and Sereti (2024)](https://doi.org/10.82665/qagt.42.1_1) (Proposition 2.3), whose Questions 5.26 and 5.27 concern the broader study and computation of relative small and large inductive dimensions for finite and Alexandroff spaces. The clique formula concerns the two specific index-one small dimensions only; it is not a solution of all those questions. We count the original comparison question alone.

## AI Usage

OpenAI Dot developed the proof, the finite-space formula, and the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, mathematical proof, and related literature.
