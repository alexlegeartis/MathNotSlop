# The historical question

Question 11 appears on p. 31 of (Ceder and Levi 1985). Their Example 12 exhibits an open map with stronger unrestricted obstruction; Question 11 imposes Borel class 2. Grande’s universal graph construction cited in their Addendum answers the distinct Question 3. Our construction uses a related universal code and two separated alternatives on every interval. A separate rational multifunction note addresses Questions 8 and 4 via the same coding device but a different closed-trigger mechanism.

# A universal code for first-class functions

Let $D\subset(0,1)$ be a closed Cantor set homeomorphic to $\prod_{n\ge2}\{1,\ldots,n\}$. Fix a countable dense sequence $(u_i)$ in $C(\mathbb R,\mathbb R)$ with the compact-open topology. For a point $x\in D$ with code $(a_n(x))$, define $$h_n(x)=u_{a_n(x)}(x).$$ Each $h_n$ is continuous on $D$ and extends continuously to $\mathbb R$. For every Borel class 1 real function $g$ on $\mathbb R$, there is $x\in D$ such that $h_n(x)\to g(x)$. Indeed by the Lebesgue–Hausdorff theorem such $g$ is a pointwise limit of continuous functions. Approximate the $j$th continuous approximant uniformly on $[-j,j]$ by $u_{i_j}$ to error $1/j$. Choose increasing block starts $n_j\ge i_j$ and let $a_n=i_j$ for $n_j\le n<n_{j+1}$, with arbitrary valid initial coordinates. At each point of $D$ the resulting approximants converge to $g$, and in particular at its own coded point. This diagonal coding is in the spirit of Grande’s earlier class-2 graph construction credited by (Ceder and Levi 1985); we use it below in a different setting.

# Two alternatives on every interval

Enumerate all pairs $(I_j,M_j)$ where $I_j$ is a bounded rational open interval and $M_j$ a positive integer. Recursively choose two disjoint compact Cantor sets $K_{j,1},K_{j,2}\subset I_j$, disjoint from all preceding sets. This is possible because any finite union of compact nowhere dense sets leaves an open subinterval, which contains two such Cantor sets. Let $\delta_j>0$ denote the distance between the pair, choose $0<\varepsilon_j<\delta_j/2$, and choose continuous surjections $b_{j,k}:K_{j,k}\to[-M_j,M_j]$.

Define a point of $K_{j,k}$ to be good if either $b_{j,k}(y)\notin D$ or $$|h_n(b_{j,k}(y))-y|>\varepsilon_j
 \quad\text{for infinitely many }n.$$ Here the second condition is used on $b_{j,k}^{-1}(D)$ and the real extensions of $h_n$ may be used. Define $$f(y)=\begin{cases}
 b_{j,k}(y),&y\in K_{j,k}\text{ good},\\
 0,&\text{otherwise}.
 \end{cases}$$ Each good set is $G_\delta$ relative to its compact $K_{j,k}$: on the closed inverse of $D$, the infinitely-often condition is an intersection of open unions; the complement of the inverse is open, and the union of two $G_\delta$ sets is $G_\delta$. Thus each bad set is $F_\sigma$ relative to the compact set. For an open $U\subset\mathbb R$, the inverse $f^{-1}(U)$ includes the countable union of the good pieces in $b_{j,k}^{-1}(U)$, each $G_\delta$ in $\mathbb R$. If $0\in U$, add the bad pieces (each $F_\sigma$) and the complement of the union of the compact Cantor sets (a $G_\delta$). In either case this inverse is $\Sigma^0_3$. This is precisely Borel class 2.

# Openness and diagonal exclusion

Fix $j$ and $x\in[-M_j,M_j]$ and pick preimages $y_k\in K_{j,k}$ with $b_{j,k}(y_k)=x$. If $x\notin D$ both are good. Otherwise at least one is good: if both were bad then all sufficiently late $h_n(x)$ would lie within $\varepsilon_j$ of both $y_1$ and $y_2$, contradicting their separation $\delta_j>2\varepsilon_j$. Hence $f(I_j)\supset[-M_j,M_j]$ for every enumerated pair. Every nonempty open interval contains a bounded rational interval, and for that interval the enumeration contains every positive integer bound $M_j$. Consequently $f(I)=\mathbb R$ for every nonempty open interval; $f$ is open and surjective.

Suppose $g:\mathbb R\to\mathbb R$ is a Borel 1 right inverse. By the universal code, some $x\in D$ satisfies $h_n(x)\to g(x)$. Since $x\ne0$ and $f(g(x))=x$, the point $g(x)$ belongs to a good piece $K_{j,k}$ and $b_{j,k}(g(x))=x$. As $x\in D$, goodness requires $|h_n(x)-g(x)|>\varepsilon_j$ infinitely often. This contradicts convergence and completes the full negative answer.

# AI Usage

OpenAI Dot screened the historical question and developed the universal code with paired Cantor alternatives.

# AI Reviewers

The root independently checked the primary question, Borel class calculation, openness and diagonal argument. No human peer review or formal verification is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-cl" class="csl-entry">

Ceder, Jack G., and Sandro Levi. 1985. “On the Search for Borel 1 Selections.” *Časopis Pro Pěstování Matematiky* 110 (1): 19–32. <https://doi.org/10.21136/CPM.1985.118219>.

</div>

</div>
