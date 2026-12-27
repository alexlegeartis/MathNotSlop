::: slopquestion
Conjecture 7.1: "The proportion $R_n$ tends to 0 when $n$ tends to infinity." Here $R_n=|W_n\setminus\mathrm{Simp}_n|/n!$.
:::

# Six disjoint root types

Write $w_n=|W_n|$, $s_n=|\mathrm{Simp}_n|$. The source's unique simple inflation (Theorems 2.9 and 3.2 and Observation 3.5) gives a simple skeleton of arity at least four, whose children are singletons or blockwise simple permutations of sizes at least four. The size-two base convention in the source's table does not allow size-two internal factors: Remark 3.7 excludes sizes two and three from the recursion. A nonsimple element has a nonsingleton root child. In particular any proper root child has size at most $n-3$, and each is an interval of consecutive positions and values.

Under uniform measure on $S_n$, the probability of an interval of size $j$ is at most $(n-j+1)^2/\binom nj$, by choosing the position and value starts. The sum for $7\le j\le n-5$ is $O(n^{-5})$: $j=7$ contributes $O(n^{-5})$, at most $n$ middle terms $8\le j\le n-8$ are each $O(n^{-6})$, and the final three terms have bounded numerators and denominators at least of order $n^5$.

There are six disjoint configurations of root child sizes giving the following controlled decomposition: $$\begin{aligned}
w_n-s_n={}&2(n-3)s_{n-3}+6(n-4)s_{n-4}+46(n-5)s_{n-5}\\
&+4\binom{n-6}2s_{n-6}+8w_{n-3}+30w_{n-4}
+O(n!n^{-5}).
\end{aligned}$$ The first four terms are respectively one child of size $4,5,6$ or two children of size $4$, with all others singleton. The coefficients use $w_4=2,w_5=6,w_6=46$ and the root slot choices. The last two terms are one giant child of size $n-3$ or $n-4$, respectively; the remaining children must be singleton, giving $4s_4=8$ and $5s_5=30$. These configurations are disjoint for all sufficiently large $n$.

Indeed, after excluding giant children and the middle-size intervals, all root sizes belong to $\{1,4,5,6\}$. Every configuration not counted has either two disjoint intervals of sizes $a,b\in\{4,5,6\}$ with $a+b\ge9$, or three size-four disjoint intervals. The two-interval specification has at most $n^4$ start choices and probability $a!b!(n-a-b)!/n!=O(n^{-a-b})$ per specification, so its total is $O(n^{-5})$. The analogous triple bound is $O(n^6(4!)^3(n-12)!/n!)=O(n^{-6})$. This proves the controlled error without presupposing the conjecture. The six types are counted irrespective of deeper intervals.

# Evaluation

Since $w_m,s_m\le m!$, the decomposition first yields $R_n=O(n^{-2})$. Albert--Atkinson--Klazar [@aak2003 Theorem 5] give $$s_m/m!=e^{-2}\bigl(1-4/m+2/[m(m-1)]+O(m^{-3})\bigr).$$ Consequently $w_m/m!=e^{-2}(1-4/m+O(m^{-2}))$. Dividing the six terms by $n!$ and multiplying by $e^2$ gives, to error $O(n^{-5})$ respectively, $$2n^{-2}-8n^{-3}-24n^{-4},\quad
6n^{-3}-12n^{-4},\quad46n^{-4},\quad
2n^{-4},\quad8n^{-3}-8n^{-4},\quad30n^{-4}.$$ For example, the first uses $(n-3)/[n(n-1)(n-2)]=n^{-2}(1-2/n^2+O(n^{-3}))$ and the simple ratio at $m=n-3$ is $e^{-2}(1-4/n-10/n^2+O(n^{-3}))$. The sum gives $$R_n=e^{-2}(2n^{-2}+6n^{-3}+34n^{-4}+O(n^{-5})).$$

# Scope and priority

The source's exact recursive characterization and the simple-permutation asymptotics of Albert--Atkinson--Klazar are essential prior results. The new argument classifies six root configurations and controls the residual interval probability for the specific blockwise class. No claim concerns the separate gamma-positivity conjecture. Exact formal series extraction matched the source's counts at sizes $4$ through $12$ and was checked through $90$, independently of the proof. Targeted searches of current literature and archives did not locate an earlier proof of Conjecture 7.1; absolute priority is not asserted.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot derived a six-type decomposition and checked exact formal-series coefficients through n=90. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent mathematical and primary-source review by OpenAI Dot passed on 27 December 2026; no human or Lean verification.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
