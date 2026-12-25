# Two conjectures on weighted tree depths (2017)

# Original questions {#original-questions .unnumbered}

Aguech, Amri and Sulzbach [@AAS2017] define the weighted depth of a node as the sum of the labels on its path to the root, including both endpoints, and the total weighted path length as the sum over all nodes. Section 3, paragraph *Random recursive trees*, states that the total weight $Q_n$ and its standard deviation have order $n^2$, and conjectures a non-trivial distributional limit of $n^{-2}Q_n$. We show this limit is the constant $1$, with a smaller and explicit nondegenerate fluctuation scale.

In Section 4.2, paragraph *The curvature*, they conjecture that the density $f_t$ of their limiting weighted silhouette $\Xi(t)$ is convex for $0<t\le1/3$ and concave for $1/3\le t<1/2$. We establish both statements with strictness away from $1/3$. The precise source passages are pp. 9 and 17 of the July 2017 preprint, corresponding to pp. 1938 and 1947 of the journal version.

::: center
"the sequence $(n^{-2}Q_n)$ converges in distribution to a non-trivial limit"

(Aguech, Amri and Sulzbach, 2017, p. 9.)
:::

::: center
"$f_t$ is convex for $t\le 1/3$ and concave for $1/3\le t<1/2$"

(ibid., p. 17.)
:::

# The recursive tree {#the-recursive-tree .unnumbered}

::: theorem
**Theorem 1**. *Let $Q_n$ be the total weighted path length of the uniform recursive tree on $\{1,\ldots,n\}$. Write $H_n=\sum_{j=1}^n j^{-1}$. Then $$\mathbb E Q_n=n^2,\qquad
 \operatorname{Var}Q_n=\frac{n^2(n+7)}2-2n(n+1)H_n
   \sim\frac{n^3}2.$$ Furthermore, $Q_n/n^2\to1$ almost surely and in $L^2$, and $$\frac{Q_n-n^2}{n^{3/2}}\ \xrightarrow{\mathrm d}\
 \mathcal N(0,1/2).$$*
:::

::: proof
*Proof.* Construct the tree by choosing the parent $U_j$ of each vertex $j\ge2$ uniformly from $\{1,\ldots,j-1\}$, independently; let $\mathcal F_j$ contain all parent choices through $j$. The weighted depth $W_j$ satisfies $W_1=1$, $W_j=j+W_{U_j}$. Put $Q_j=\sum_{i\le j}W_i$. Then $$\mathbb E[Q_j\mid\mathcal F_{j-1}]
 =Q_{j-1}+j+\frac{Q_{j-1}}{j-1}.$$ It follows that $\mathbb E Q_j=j^2$ and $Z_j=Q_j/j-j$ is a martingale with increments $$D_j=\frac{W_{U_j}-Q_{j-1}/(j-1)}j.$$ Define $A_j=j^{-1}\sum_{i\le j}W_i^2$. Squaring the depth recursion gives $$A_j=A_{j-1}+j+\frac{2Q_{j-1}}{j-1}+\eta_j,$$ where $$\eta_j=2\big(W_{U_j}-Q_{j-1}/(j-1)\big)
      +\frac{W_{U_j}^2-A_{j-1}}j$$ is a martingale difference. Hence $\mathbb E A_j=(3j^2-j)/2$. The conditional variance of $D_j$ is $$\mathbb E[D_j^2\mid\mathcal F_{j-1}]
 =\frac{A_{j-1}-(j-1+Z_{j-1})^2}{j^2}.$$ By martingale orthogonality, $V_j=\mathbb E Z_j^2$ therefore obeys $$V_j=\left(1-\frac1{j^2}\right)V_{j-1}
       +\frac{(j-1)(j-2)}{2j^2},\qquad V_1=0.$$ The product $\prod_{j=k+1}^n(1-j^{-2})=k(n+1)/(n(k+1))$, or direct substitution, solves this recurrence as $$V_n=\frac{n+7}{2}-\frac{2(n+1)}n H_n.$$ Multiplication by $n^2$ gives the asserted variance.

For moment control, the strict ancestors of vertex $i$ are distributed as independent Bernoulli indicators with probabilities $1/j$, $1\le j<i$; see [@KubaPanholzer2007]. Indeed the descending chain of uniform parents, started above $j$, hits $j$ with probability $1/j$, by induction on its starting label. Conditional on hitting a designated ancestor, parent choices below and at that ancestor are independent of the preceding path. Iterating over any descending collection proves the product intersection probabilities and thus independence. For every fixed $s>0$, $$\mathbb E e^{sW_i/i}
 =e^s\prod_{j<i}\left(1+\frac{e^{sj/i}-1}{j}\right)
 \le e^{s+se^s}.$$ Thus $\mathbb E W_i^r=O_r(i^r)$ for every fixed $r>0$. Averaging over $U_j$ and applying Jensen to conditional means gives $\mathbb E D_j^4=O(1)$, $\mathbb E\eta_j^2=O(j^2)$.

The martingale $\sum_{j\le n}D_j/j$ is bounded in $L^2$, and therefore converges almost surely. Kronecker's lemma gives $Z_n/n\to0$ almost surely; the explicit variance gives the same in $L^2$. In addition, $$A_n=\frac{3n^2-n}{2}
        +2\sum_{j=2}^n Z_{j-1}+\sum_{j=2}^n\eta_j.$$ The second term is $o(n^2)$ almost surely from $Z_j/j\to0$. For the third, $\sum_j\mathbb E\eta_j^2/j^4<\infty$, so martingale convergence and Kronecker again give $o(n^2)$ almost surely. Consequently $A_n/n^2\to3/2$ almost surely, and the conditional variances of the martingale increments converge almost surely to $1/2$.

The martingale central limit theorem now applies: averaged predictable variance converges to $1/2$ by Cesàro, and the conditional Lindeberg sum, after scaling by $\sqrt n$, has expectation at most $$\frac1{\varepsilon^2 n^2}\sum_{j\le n}\mathbb E D_j^4
 =O_\varepsilon(n^{-1}).$$ We obtain $Z_n/\sqrt n\Rightarrow\mathcal N(0,1/2)$, completing the proof. ◻
:::

# Curvature of the weighted silhouette {#curvature-of-the-weighted-silhouette .unnumbered}

In the notation of [@AAS2017 Proposition 1 and Eq. (28)], $f_t$ is the smooth positive density on $(0,1)$ of the limiting label along the infinite search-tree path with binary parameter $t$. We need only three properties established there: $$f_{1-t}(x)=f_t(1-x),\qquad
 xf_t'(x)=-f_{2t}(x)\quad(0<t<1/2),\qquad
 f_t(1-)=0\quad(0<t<1/2).$$ The authors also establish the boundary densities $f_{1/2}(x)=1$ and $f_{1/3}(x)=2(1-x)$.

::: theorem
**Theorem 2**. *For every $x\in(0,1)$, the second derivative satisfies $$f_t''(x)>0\quad(0<t<1/3),\qquad
 f_t''(x)<0\quad(1/3<t<1/2).$$ At $t=1/3$ the density is linear. This proves both inequalities in the curvature conjecture.*
:::

::: proof
*Proof.* For $0<t\le1/4$, differentiation gives $$xf_t''(x)=-f_t'(x)-f_{2t}'(x)>0,$$ since $f_t'<0$ by the displayed identity and $f_{2t}'\le0$, including the uniform endpoint $2t=1/2$.

For $1/4<t<1/2$ put $s=1-2t\in(0,1/2)$ and $y=1-x$. Reflection and differentiation give $$x^2f_t''(x)=f_s(y)+(1-y)f_s'(y).$$ If $f_s$ is strictly convex, its tangent at $y$ has value strictly below $f_s(1-)=0$ at $1$, so the right-hand side is strictly negative. Strict concavity reverses the inequality. The strict tangent inequalities hold even at the limiting endpoint: integrate the strictly monotone derivative on a nonempty interval to the right of $y$, then take the endpoint limit.

The transformation $t\mapsto1-2t$ reverses the sign of $t-1/3$ and doubles its absolute value. Unless $t=1/3$, iterating must leave $(1/4,1/2)$ after finitely many steps; since its image lies within $(0,1/2)$, it lands in $(0,1/4]$. Starting from the strict convexity already proved there, and reversing both the curvature and the parameter-side sign at each backward step, proves the claimed classification for every $t\ne1/3$. The known linear density at $1/3$ completes the conjecture. ◻
:::

# Related Work and scope {#related-work-and-scope .unnumbered}

Kuba--Panholzer [@KubaPanholzer2007] derived individual weighted depths and distances in increasing trees, including the independent-ancestor representation used above. Our recursive-tree result concerns the sum over all nodes, not the distribution of one node's depth. The distinction between weighting path labels and choosing parents according to attachment weights is important. For the silhouette, the original paper already supplies the density identities, convexity on $t\le1/4$, linear boundary case and several concave rational examples. The new argument extends the curvature assertion to the entire real parameter range. Targeted searches of the later literature, including work from 2025 onward, and the current MathNotSlop and Left to Solve catalogues did not locate either exact resolution. This is not a claim of absolute priority.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the aggregate martingale variance calculation, corrected Gaussian scaling, and strict-curvature iteration, and prepared this note. The individual weighted-depth result and original density identities were identified and credited during source verification.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent review within OpenAI Dot checked both original conjectures, the weighted-depth recursions, exact variance, ancestor moment bound, martingale convergence and central limit theorem, and the reflection and strict-curvature argument. Both proofs passed that review. No human or proof-assistant verification is claimed.
