::: slopquestion
Does I-convexity imply C-convexity? Does H-convexity imply Q-convexity? Also, is C-convexity self-dual (the first clause of Problem 3)?
:::

Let $r_G(A)=\inf_{z\in G}\sup_{a\in A}\|z-a\|$ for bounded nonempty sets. The original paper defines $${\rm CR}(X)=\sup_K r_K(K)/r_X(K),\qquad R(X)=\sup_A r_A(A)/r_X(A),$$ where $K$ ranges over nontrivial compact convex subsets and $A$ over nontrivial bounded convex subsets, respectively. C-convexity means $\mathrm{CR}(X)<2$. By translating about an approximate absolute center, rescaling, and finite-net approximation, $\mathrm{CR}(X)$ is the supremum of $r_K(K)$ over polytopes $K\subset B_X$. Indeed, if a finite set $F\subset K$ has Hausdorff error at most $\delta$, then $r_{\operatorname{conv}F}(\operatorname{conv}F)\ge r_K(K)-\delta$. Both constants are at most two.

For $n\ge2$ and $\epsilon>0$, I$(n,\epsilon)$-convexity means that every $x_1,\dots,x_n\in B_X$ satisfies $$\min_i\left\|\sum_{j\ne i}x_j-x_i\right\|<n-\epsilon.$$ I-convexity means existence of such $n,\epsilon$.

# Finite minimax

::: theorem
**Theorem 1**. *If $X$ is I$(n,\epsilon)$-convex, then $${\rm CR}(X)\le 2-\frac{\epsilon}{n(n-1)+1}.$$ Consequently I-convexity and C-convexity are equivalent.*
:::

::: proof
*Proof.* Suppose $\mathrm{CR}(X)>2-\delta$. Choose a finite set $A=\{a_1,\ldots,a_m\}\subset B_X$ with $r_K(K)>2-\delta$, $K=\operatorname{conv} A$. For any probability vector $p$ on $A$, put $z_p=\sum p_j a_j$. Some $y\in A$ satisfies $\|z_p-y\|>2-\delta$, since distances to the convex hull are bounded by the maximum over its generators. Take a norm-one real supporting functional $f$ for $z_p-y$. Necessarily $$f(y)<-1+\delta,\qquad \sum p_jf(a_j)>1-\delta .$$ The second inequality persists on a relatively open neighborhood of $p$. Compactness gives a finite list of pairs $(f_\ell,y_\ell)$ such that every $p$ has at least one of these witnesses.

By finite convex separation, there is a probability distribution $\lambda$ on these pairs satisfying $$\sum_\ell\lambda_\ell f_\ell(a_j)>1-\delta
              \quad\text{for every }j .$$ Indeed, if the convex hull of the row vectors $(f_\ell(a_j))_{j=1}^m$ missed the open upper orthant with every coordinate above $1-\delta$, a separating functional would have nonnegative coefficients (normalize their sum to one) and have value at most $1-\delta$ on every row. This is impossible by the witnesses for that probability vector.

Draw $n$ pairs independently according to $\lambda$ and denote them by $(g_i,x_i)$. Every diagonal satisfies $g_i(x_i)<-1+\delta$. For $i\ne j$, condition on the $j$th pair; its point belongs to $A$, so $\mathbb E[1-g_i(x_j)]<\delta$. The deficits are nonnegative. There is therefore a realization with $$D:=\sum_{i\ne j}(1-g_i(x_j))<n(n-1)\delta .$$ For each $i$, evaluating the signed sum by $g_i$ gives $$\left\|\sum_{j\ne i}x_j-x_i\right\|
             >n-\big(n(n-1)+1\big)\delta .$$ Choose $\delta=\epsilon/(n(n-1)+1)$ to obtain the asserted estimate.

Conversely, if $X$ fails I-convexity, for every $n$ and $\eta>0$ there exist $x_i\in B_X$ with all these signed-sum norms at least $n-\eta$. Norming functionals $g_i\in B_{X^*}$ then have $$g_i(x_i)\le-1+\eta,\qquad g_i(x_j)\ge1-\eta\quad(j\ne i),$$ since all deficits from the signed extremal values are nonnegative and their row sum is at most $\eta$. For $z=\sum p_jx_j$ choose $i$ with $p_i\le1/n$. Then $$\|z-x_i\|\ge g_i(z-x_i)\ge(1-1/n)(2-2\eta).$$ Thus $\mathrm{CR}(X)=2$ by taking $n\to\infty$ and $\eta\to0$. This last argument is the reverse implication established in the original Proposition 2.4. ◻
:::

# Duality and the second clause

The failure of I-convexity is characterized by the near-sign matrices in the last argument, and their diagonal/off-diagonal pattern is symmetric. Interchanging $x_i$ and $g_i$ via the embedding $X\hookrightarrow X^{**}$ proves non-I-convexity of $X^*$ from that of $X$. Conversely, given such pairs in $B_{X^*}\times B_{X^{**}}$, Goldstine's theorem approximates each bidual element on the finite list of functionals by a vector of $B_X$ to arbitrary accuracy, then transpose. This recovers the original authors' self-duality of I-convexity. The theorem now proves that C-convexity is self-dual, answering that clause of Problem 3.

The original hyperplane projection constant is $$H(X)=\sup_{f\in S_{X^*}}\ \inf_{f(z)=1}\|I-f\otimes z\|.$$ H-convexity ($H(X)<2$) is equivalent to $R(X)<2$ by [@af Proposition 1.5(a)]. In reflexive spaces, $R(X)=\mathrm{CR}(X)$ by their Lemma 1.9: after $A$ is normalized into $B_X$, centers in the convex hull of any finite subset satisfy the finite radius bound, and weak compactness and the finite intersection property give a center of the whole closed convex hull with that bound. The original Proposition 3.3 also shows that Q-convexity implies J-convexity, which is equivalent to superreflexivity.

Use exactly the original Example 2.9. Let $Y$ be James' nonreflexive uniformly nonoctahedral Banach space [@james]. It is I$(4,\epsilon_0)$-convex for some $\epsilon_0>0$ by [@af Lemma 2.1]: deleting the fourth vector from the four one-negative sums gives the four sign patterns (up to global sign) on the first three vectors, contradicting uniform nonoctahedrality if every sum has norm near four. Let $X$ be the $\ell_2$-sum of all nonzero finite-dimensional subspaces of $Y$. By [@af Lemma 2.7], this sum is I-convex. For clarity, the sum assertion in this case follows directly: if four unit-ball vectors had all one-negative sums approaching norm four, their scalar block-norm vectors would have sum norm approaching four, hence would converge pairwise to each other in $\ell_2$. Scale the blocks of the four vectors to have equal block norms $b(E)$, chosen to be the first vector's norms (use any unit vector in a formerly zero block if the target norm there is positive); this changes them by $o(1)$ in the sum norm. In each block at least one signed sum has norm at most $(4-\epsilon_0)b(E)$ and all others at most $4b(E)$. The sum of squares of the four global signed-sum norms is therefore at most $$\big(3\cdot16+(4-\epsilon_0)^2\big)\|b\|_2^2
             \le 64-8\epsilon_0+\epsilon_0^2<64 ,$$ a contradiction. The $\ell_2$-sum is reflexive, but not superreflexive, since $Y$ is finitely represented in it. The theorem gives C-convexity and reflexivity then gives H-convexity. It is not Q-convex. Thus the second question of Problem 4 has a negative answer. The construction itself is the original authors' example; only its new implication is asserted here. Kolwicz and Płuciennik [@kp] addressed the corresponding equivalences in the specific class of Musielak--Orlicz function spaces; our result applies to arbitrary normed spaces.

# Consequences for earlier implications

The first five statements of the original Corollary 1.10 ask whether C-convexity implies H-convexity, reflexivity, or superreflexivity; whether H-convexity is a superproperty; and whether H-convexity implies superreflexivity. All five are false. Indeed the preceding James space $Y$ is nonreflexive but C-convex, giving the second and third failures; $X$ is H-convex but not superreflexive, giving the fifth. The first and fourth follow by the equivalences established in the original Corollary 1.10. More concretely, its proof recalls that a nonsuperreflexive space finitely represents a flat space. Apply this to $Y$: such a space inherits I-convexity (the finite sign condition) hence C-convexity by the theorem, while it fails H-convexity by the original Example 1.7. It is finitely represented in $X$ as well, giving the fourth failure. We leave the sixth statement (whether H-convex Banach spaces are necessarily reflexive), H-self-duality, and the renormability question outside the present scope.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the finite minimax and random-row argument, checked its implications through the original paper's existing results and examples, and screened later literature and public problem databases. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the original numbered questions, finite minimax separation, sign-matrix equivalence, duality and the implications from the original reflexive example. No human peer review or Lean formalization is claimed.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
