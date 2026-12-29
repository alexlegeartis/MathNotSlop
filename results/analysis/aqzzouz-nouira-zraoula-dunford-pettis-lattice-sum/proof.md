# Compact Dunford–Pettis operators without the proposed lattice decomposition (2005)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## The question

Question 2.27, p. 59 of Aqzzouz, Nouira and Zraoula [Aqzzouz–Nouira–Zraoula 2006](https://doi.org/10.1016/j.jmaa.2005.10.083), published in 2006 and available online 28 December 2005. It asks for equivalence of the compactness property and the asserted direct sum. The lattice direct-sum interpretation is the one used explicitly in their positive block-operator Example 2.9 on pp. 53--54. The exact journal-layout text is available through the [coauthor's copy](https://www.academia.edu/180627140/About_positive_Dunford_Pettis_operators_on_Banach_lattices); the official publisher's PDF could not be retrieved.

> Question 2.27 (paraphrase): Is every Banach lattice $E$ on which each positive Dunford--Pettis operator $E\to E$ is compact a lattice direct sum $F\oplus G$, where $F$ and $F^*$ have order-continuous norms and $G^*$ is discrete with order-continuous norm?

## Counterexample

Let $X=L^2([0,1])$ over the real scalars with Lebesgue measure and its natural order. Consider the Banach lattice 

$$
E=c(X)=\left\{(x_n)_{n\ge1}:x_n\in X,\ 
        x_n\text{ converges in }X\right\},
\qquad \|(x_n)\|_E=\sup_n\|x_n\|_X,
$$

 with coordinatewise order. Denote the norm limit of $x_n$ by $x_\infty$. The lattice operations preserve norm convergence since the absolute-value map on $L^2$ is norm Lipschitz. Thus $E$ is a closed sublattice of the space of bounded sequences in $X$.

**Theorem.**

Every Dunford--Pettis operator from $E$ into any Banach space is compact. Nevertheless, $E$ is not lattice isomorphic to any direct sum $F\oplus G$ for which $F$ and its dual have order-continuous norms and $G^*$ is discrete with order-continuous norm.

**Proof.**

*Proof.* First we establish the following description of the dual as a Banach lattice: 

$$
E^*=\ell^1(\mathbb N\cup\{\infty\};X^*).
 \tag{1}
$$

 The family $(\varphi_n)_{n\ge 1},\varphi_\infty$ acts by 

$$
\Phi(x)=\sum_{n\ge1}\varphi_n(x_n)+\varphi_\infty(x_\infty).
 \tag{2}
$$

 To prove this representation, let $i_n:X\to E$ embed a vector at the $n$-th coordinate with zero elsewhere, and let $J:X\to E$ be the constant-sequence embedding. For $\Phi\in E^*$, put $\varphi_n=\Phi i_n$. For any finite family of indices, one may simultaneously test these coordinate functionals on independently chosen vectors of norm at most one, approximating their norms with positive sign. The resulting sequence has finite support and norm at most one. Hence $\sum_n\|\varphi_n\|\le\|\Phi\|$. Define 

$$
\varphi_\infty=\Phi J-\sum_{n\ge1}\varphi_n.
$$

 The series converges in $X^*$. Since $x-Jx_\infty\in c_0(X)$, its finite truncations converge in $E$; evaluating $\Phi$ gives (2). Conversely every summable family defines a bounded functional by (2). Evaluation on $i_nu$ and $Ju$ proves uniqueness. The triangle inequality gives $\|\Phi\|\le\sum_{n\le\infty}\|\varphi_n\|$. For the reverse inequality, test finitely many coordinate functionals and $\varphi_\infty$ on respective near-maximizing unit vectors of positive sign, using the vector chosen for $\varphi_\infty$ at all unchosen coordinates. The omitted terms have absolute contribution at most the summable tail, which tends to zero as the finite set increases. This proves equality.

If $\Phi\ge0$, testing on $i_nu$ for $u\ge0$ gives $\varphi_n\ge0$. For a nonnegative vector $u$, put $z^{(m)}(u)=(0,\dots,0,u,u,\dots)$, with $m$ initial zeros. Then 

$$
0\le\Phi(z^{(m)}(u))=\varphi_\infty(u)+\sum_{n>m}\varphi_n(u)
 \longrightarrow\varphi_\infty(u).
$$

 Thus $\varphi_\infty\ge0$ as well. Conversely a nonnegative family gives a positive functional by (2). This proves the claimed isometric order identification (1).

The space $E^*$ is separable, because $X^*=L^2([0,1])$ is separable and (1) is a countable $\ell^1$-sum. Every bounded sequence in $E$ therefore has a weakly Cauchy subsequence: take a dense countable family in the dual and extract a diagonal subsequence along which each of these scalar evaluations converges. The boundedness of the sequence and density of the family imply the Cauchy property for every dual evaluation.

Let $T:E\to Y$ be a Dunford--Pettis operator; by definition it maps weakly compact sets to norm-compact sets. In particular it sends weakly null sequences to norm-null sequences, because a weakly null sequence together with its limit is weakly compact, and every norm-convergent subsequence of its image has weak limit zero. If $(v_j)$ is weakly Cauchy but $(Tv_j)$ is not norm Cauchy, choose indices $j_k,\ell_k\to\infty$ with $\|Tv_{j_k}-Tv_{\ell_k}\|\ge\epsilon>0$. The sequence $v_{j_k}-v_{\ell_k}$ is weakly null, a contradiction. Thus $T$ takes weakly Cauchy sequences to norm-Cauchy sequences. Every bounded sequence admits such a subsequence, so the image of the unit ball is relatively norm compact. This proves compactness.

Now fix $u\ge0$ in $X$ with $\|u\|_X=1$. The tails $z^{(m)}(u)$ decrease in the coordinatewise order, with infimum zero in $E$: each finite coordinate of every nonnegative lower bound must be zero, hence the lower bound is the zero sequence. But $\|z^{(m)}(u)\|_E=1$ for every $m$. Therefore the norm of $E$ is not order continuous.

The dual in (1), however, is atomless. By Riesz representation each coordinate is the nonatomic lattice $L^2([0,1])$. If a nonzero positive functional has a nonzero coordinate density $h\ge0$, split $\{h>0\}$ into two disjoint measurable subsets of positive measure. Replacing that coordinate by $h\mathbf1_A$ on one of the subsets and all other coordinates by zero gives a nonzero positive functional below the original one which is not its scalar multiple. Hence no nonzero positive functional is an atom.

Suppose $E$ were isomorphic as a Banach lattice to $F\oplus G$ with the proposed properties. The adjoint of the lattice isomorphism is an order isomorphism between $E^*$ and $F^*\oplus G^*$, since both it and its inverse are positive. If $G\ne0$, then $G^*\ne0$; discreteness yields a nonzero atom of $G^*$, which is also an atom in the direct sum when embedded with zero $F^*$-coordinate. This contradicts atomlessness of $E^*$. Thus $G=0$. In that event $E$ would be lattice isomorphic to $F$, whose norm is order continuous. But an order isomorphism preserves decreasing nets with infimum zero, and equivalent norms preserve norm convergence. This contradicts the tail sequence above. ◻

## Related Work

The opposite implication, from the proposed direct sum to compactness of positive Dunford--Pettis self-maps, already follows from the source's Theorem 2.2(i),(ii) and Example 2.9: each block of a positive Dunford--Pettis map on the coordinatewise direct sum is itself positive and Dunford--Pettis, and the two alternatives for the domain block make it compact.

The compactness argument for our example is a direct elementary instance of the classical criterion of Odell: every Dunford--Pettis operator out of a Banach space containing no isomorphic copy of $\ell^1$ is compact. This criterion is recorded in Rosenthal's addendum on p. 377 of [Rosenthal 1977](https://doi.org/10.2307/2373824) and in Emmanuele's Theorem 1 [Emmanuele 1986](https://www.iris.unict.it/handle/20.500.11769/47788). In the present example, separability of the dual gives the needed weakly Cauchy subsequences without invoking the general criterion. The contribution is the order-theoretic obstruction in this specific lattice, not a new compactness criterion for arbitrary Banach spaces.

The scalar lattice $c$ and the lattice sum $c\oplus L^2$ already appear in the source's Examples 2.23 and 2.9. The authors' earlier note [Aqzzouz–Nouira–Zraoula 2005](https://doi.org/10.1016/j.crma.2004.11.015) likewise treats $c\oplus L^2$ and certain order-complete cases, but does not state the full sum question. Our $c(L^2)$ is not that sum: its dual has no atoms. Indeed the example is linearly isomorphic as a Banach space to $c_0(L^2)\oplus L^2$ via $x\mapsto(x-Jx_\infty,x_\infty)$, a map that is not an order isomorphism. The conclusion concerns exactly the lattice direct sum in Question 2.27, not arbitrary linear decompositions. The two positive sufficient conditions in the original problem are classical [Aliprantis–Burkinshaw 1982](https://doi.org/10.1090/S0002-9947-1982-0670929-1); [Aqzzouz–Nouira–Zraoula 2006](https://doi.org/10.1016/j.jmaa.2005.10.083).

## AI Usage

OpenAI Dot developed the specific counterexample and its proof, including the coordinate description of the dual and the obstruction to an order direct sum.

## AI Reviewers

An independent OpenAI Dot mathematical research agent checked the full immutable proof, the precise source question and its lattice interpretation, the classical compactness criterion and the scoped priority evidence. The review found no mathematical or source defect and identified the precise Odell attribution in Rosenthal's 1977 addendum. No claim of human review or formal kernel verification is made.
