# Problem and formula

Let $R=[r]$, let $1\le a\le r/2\le b\le r-1$, and assume $a>r-b$. Gronau and Proske [@gronaupros82 §7, Problem 2, pp. 450--451] ask for the maximum $|\mathcal F|$ over families with $a\le |F|\le b$ such that a pair $F,G$ with $F\cup G=R$ must be complementary. Their §6.2 treats the opposite regime $a\le r-b$. This is their case 2.6, not the simultaneous intersection and union conditions of Problems 1 and 3.

For their ordered-pair convention, order the distinct proper nonempty sets by nondecreasing size. Each pair in that order has an element of the second set outside the first, so condition $A$ in their notation is automatic. The alternatives $ABC$ or $ACD$ then express that the union is proper; $AB\overline D$ expresses a complementary pair. Thus this order realizes the literal Boolean condition whenever the verbal condition holds. Conversely, a pair satisfying their condition cannot cover without being complementary. Repetition never satisfies $A$.

::: theorem
**Theorem 1**. *Put $$h=\lceil r/2\rceil,\qquad
 H=\sum_{k=a}^{\lfloor r/2\rfloor}\binom rk,\qquad
 S=\sum_{\ell=r-b}^{a-1}\binom{r-1}{\ell-1}.$$ The requested maximum is $$H+\begin{cases}
\displaystyle\max\!\left\{0,S-\binom{r-1}{h-1}\right\}, & r\ \text{even},\\[4pt]
\displaystyle\max\!\left\{S,\binom{r-1}{h-2}\right\}, & r\ \text{odd}.
\end{cases}$$*
:::

# Low ranks and their shadow cost

Complement all sets. The admissible ranks are now $c=r-b$ through $d=r-a$, and two members may be disjoint only if complementary. Let $\mathcal G$ be the chosen members of size less than $h$. It is intersecting, since two of its sizes sum to less than $r$. On the other hand all sets of sizes $h,\ldots,d$ are mutually compatible: if disjoint, they must together have size $r$.

For fixed $\mathcal G$, fill all compatible high ranks. A high set is forbidden exactly when its complement properly contains some member of $\mathcal G$. For $a\le m\le r-h$, let $U_m(\mathcal G)$ be the $m$-sets properly containing a member of $\mathcal G$. The maximum extending $\mathcal G$ is consequently $$H+f(\mathcal G),\qquad
 f(\mathcal G)=|\mathcal G|-\sum_{m=a}^{r-h}|U_m(\mathcal G)|.
\tag{1}$$

For each $j<h$, replace the $j$th layer of $\mathcal G$ by a lexicographically initial family of the same size, comparing sorted coordinate tuples. Erdős--Ko--Rado [@ekr1961] bounds its size by $\binom{r-1}{j-1}$, so it is contained in the star at $1$, and all replaced layers together still intersect. For $m>j$, Kruskal--Katona [@kruskal1963; @katona1968], applied after taking complements and reversing the ground order, shows that this lex-initial replacement minimizes its upper $m$-shadow. That shadow is again lex-initial: the first $j$-subset of an $m$-set consists of its $j$ smallest elements, and the map to this subset is nondecreasing in lexicographic order. Thus the replaced shadows at rank $m$ are nested; their union is no larger than the largest old individual shadow, and in particular no larger than the old union. Formula (1) cannot decrease. It suffices to optimize over subfamilies of the small ranks of a fixed star.

# Symmetrization and the parity computation

For two subfamilies $\mathcal G,\mathcal J$ of that star, $U_m(\mathcal G\cup\mathcal J)=U_m(\mathcal G)\cup U_m(\mathcal J)$ and $U_m(\mathcal G\cap\mathcal J)\subseteq
U_m(\mathcal G)\cap U_m(\mathcal J)$. Hence $$f(\mathcal G\cup\mathcal J)+f(\mathcal G\cap\mathcal J)
 \ge f(\mathcal G)+f(\mathcal J).$$ The union of maximizers is a maximizer. Union all relabelings of one maximizer by permutations fixing $1$. This is again a maximizer and consists of full star levels. If none is chosen, the gain is zero. Otherwise let $j$ be the least selected rank. Every $U_m$ is already the entire star layer for $m>j$ and is empty for $m\le j$. Filling all remaining small star levels from $j$ through $h-1$ therefore incurs no additional cost.

The gain for this family is $$G_j=\sum_{\ell=j}^{h-1}\binom{r-1}{\ell-1}
    -\sum_{m=\max(a,j+1)}^{r-h}\binom{r-1}{m-1}.$$ Empty sums are zero. For $c\le j<a$, the first sum is largest at $j=c$ and the second is constant. If $r=2h$, this gives $S-\binom{r-1}{h-1}$; for $a\le j<h$, the gain is $\binom{r-1}{j-1}-\binom{r-1}{h-1}<0$. If $r=2h-1$, the first regime gives $S$; in the second, the gain is $\binom{r-1}{j-1}$ and is maximized at $j=h-1$. These are the claimed maxima. For a witness take no small sets or the full star ranks from the winning $j$ through $h-1$, fill all compatible high sets, and complement every member back.

#### Boundary conventions and related work.

If the initial unreduced conventions allow $b=r$, the set $R$ can occur only alone, and removing it loses no maximum. If $a>r/2$, all the allowed complement ranks are below $h$, and layerwise Erdős--Ko--Rado gives $\sum_{j=r-b}^{r-a}\binom{r-1}{j-1}$ when $b<r$, attained by the full star on those ranks. Formula (1) also reproduces the authors' known answer on the opposite side $a\le r-b$ of the straddling range. Huang, Kupavskii and Tian [@huang2026] settle the unrestricted weakly intersecting--union problem, which requires both intersection and the union condition except for complementary pairs. It differs from the one-sided, rank-restricted problem proved here.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot identified the exact source question and developed the shadow-cost reduction, star symmetrization and parity formula.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer verified the exact statement on pp. 450--451, the lex-shadow minimization and nesting arguments, the symmetrization and both parity cases.
