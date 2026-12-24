# The questions

In Section 6 of the second version of his 2018 preprint [@bergman], published in 2019, Bergman asked whether the two inequalities $$d(x,x\vee y)\le d(x,y),\qquad d(x,x\wedge y)\le d(x,y)$$ together imply completeness when every increasing and every decreasing Cauchy sequence converges. He also asked if the negative answer to Gleason's question persists for integral domains, with or without completeness. Here Gleason's question asks whether the least closed radical ideal containing an ideal is the intersection of all closed prime ideals containing it. We settle both questions.

# A countable metrized distributive lattice

::: theorem
There exists a countable discrete metrized distributive lattice satisfying both displayed inequalities and both monotone Cauchy convergence conditions, but which is not complete.
:::

::: proof
*Proof.* Let $L$ consist of all nonconstant monotone Boolean functions of finitely many of the coordinates on $\{0,1\}^{\mathbb N}$, ordered pointwise. The meet and join are pointwise minimum and maximum. Since every such function is zero at the all-zero input and one at the all-one input, both operations preserve nonconstancy. Let $$w(f)=2^{-\min\{j:j\text{ is an essential coordinate of }f\}},\qquad
 d(f,g)=\begin{cases}0&f=g,\\ \max(w(f),w(g))&f\ne g.\end{cases}$$ This is an ultrametric, and every point is isolated. The essential support of either meet or join is contained in the union of the two original supports. Thus its weight is at most $\max(w(f),w(g))$, proving both inequalities.

Any Cauchy sequence which is not eventually constant has weights tending to zero: a fixed positive lower weight forces all sufficiently late terms equal. Hence for any one of its terms, sufficiently late terms have their essential coordinates disjoint from that term's finite support. Two nonconstant Boolean functions with disjoint essential supports are incomparable (one can choose independent inputs making their values $0,1$, or $1,0$). Thus such a sequence cannot be increasing or decreasing. Every monotone Cauchy sequence is eventually constant.

The projections onto successive coordinates are Cauchy, with weights tending to zero. They are all distinct and cannot converge in the discrete topology. This proves the claim. Lattice operations are continuous since the topology is discrete. ◻
:::

# A metrized integral domain

::: theorem
There is a complete metrized integral domain of each characteristic possible for a domain, and also an incomplete example of each characteristic, with a proper closed radical ideal not contained in any closed prime ideal.
:::

::: proof
*Proof.* Let $k$ be a countable discrete integral domain (for example $\mathbb Z$ or $\mathbb F_p$). Partition $[0,1]$ up to endpoints into the dyadic cells $A_{n,i}$, $0\le i<2^n$ of length $2^{-n}$, for $n\ge1$. Write $$B_{n,i}=A_{n,i}\cup[0,2^{-n}].$$ Consider the polynomial ring $R_0=k[x_{n,i}:n\ge1,\;0\le i<2^n]$. For a monomial $m$, including the constant monomial, define $B_m$ as the intersection of the $B_{n,i}$ for variables occurring with positive exponent in $m$, with $B_1=[0,1]$. Each $B_m$ has positive measure, since finitely many such sets contain a common positive-length initial interval. If $p$ is a polynomial, put $$\|p\|=\operatorname{Leb}\Big(\bigcup_{m:\,[m]p\ne0} B_m\Big),
 \qquad d(p,q)=\|p-q\|.$$ Here $[m]p$ is the coefficient of $m$. This is a translation-invariant metric by positivity and the triangle inequality for unions. Since $B_{mm'}=B_m\cap B_{m'}$, cancellation cannot enlarge the union in a product, and $$\|pq\|\le\min(\|p\|,\|q\|).$$ Addition and multiplication are uniformly continuous; the bound on products follows directly also for differences of products. Let $R$ be the metric completion, with the uniquely extended ring operations.

We claim $R$ is an integral domain. Every Cauchy sequence of polynomials has each fixed monomial coefficient eventually constant, since a change at $m$ incurs distance at least $|B_m|>0$. Mapping a Cauchy sequence to these stabilized coefficients gives a ring homomorphism into the ring of formal series in countably many variables (all monomials of finite support, arbitrary coefficients). Multiplication is well-defined because a fixed monomial has only finitely many factors. To see injectivity, suppose the stabilized coefficients are all zero. Fix a sufficiently late polynomial $p_j$. For each of its finitely many nonzero monomials, a sufficiently late $p_l$ has zero coefficient there. The Cauchy condition then implies $$\|p_j\|\le\|p_j-p_l\|\le\varepsilon$$ uniformly over late $j$. Hence the sequence represents zero. The formal-series ring is a domain: for any two nonzero series choose finitely many variables supporting a nonzero monomial of each, and set every other variable to zero. Both restrictions are nonzero series in finitely many variables, where their product is nonzero. Thus $R$ embeds in a domain.

Map $R_0$ to the ring of measurable $k$-valued functions on $[0,1]$ modulo almost-everywhere equality by sending $x_{n,i}$ to $1_{A_{n,i}}$. Give this target the complete metric $\rho(f,g)=\operatorname{Leb}\{f\ne g\}$; completeness follows by choosing a Cauchy subsequence with summable successive disagreement probabilities and using eventual equality almost everywhere. The map is Lipschitz: if two polynomial evaluations differ, at least one monomial in their difference is nonzero on that point, which requires the point to lie in its $B_m$. Hence it extends continuously to a unital ring homomorphism on $R$. Its kernel $J$ is proper and closed; it is radical since the target is reduced, and nonzero since $x_{n,i}^2-x_{n,i}$ belongs to it and is nonzero in the embedded polynomial ring.

Suppose $P$ is a closed prime ideal of $R$ containing $J$. For each $n$, modulo $J$ the variables $x_{n,i}$ are pairwise orthogonal idempotents with sum one. Their images in the domain $R/P$ must be zero or one, with exactly one equal to one: at least one is nonzero by the sum, and two nonzero would violate the product relation. Thus for some $i_n$, $1-x_{n,i_n}\in P$. But $$\|x_{n,i_n}\|=|B_{n,i_n}|\le2^{1-n}\longrightarrow0.$$ Closedness forces $1\in P$, a contradiction. No closed prime ideal contains $J$. Its least closed radical enlargement is $J$ itself, whereas the intersection of an empty family of closed primes is the whole ring.

The same argument applies to the proper closed radical kernel in $R_0$ without taking its completion. This polynomial ring is incomplete: the partial sums of the distinct variables $x_{n,0}$ are Cauchy by summability of their norms, but their stabilized coefficient series has infinitely many nonzero monomials, so cannot be the coefficient series of any polynomial. ◻
:::

# Related work and scope {#related-work-and-scope .unnumbered}

Bergman's original measure-algebra examples answer Gleason's unrestricted question negatively even in complete rings of arbitrary characteristic; they are not domains. Our support-metric construction retains his measure-algebra obstruction in a domain. The lattice example addresses the conjunction of the two weaker radial inequalities, not the stronger nonexpansiveness hypotheses under which Bergman proved completeness.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot devised the finite-support Boolean lattice and the polynomial support-metric domain, checked the source and priority, and drafted the arguments.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI reviewer verified both original questions, the monotone Cauchy obstruction, coefficientwise embedding of the completion, the reduced quotient, and the shrinking idempotent argument.
