# Original question

For positive semidefinite matrices $A_1,\ldots,A_n$, write $W_m$ and $D_m$ for the averages of $\|A_{i_1}\cdots A_{i_m}\|_{\mathrm{op}}$ over all ordered $m$-tuples and over ordered $m$-tuples of distinct indices, respectively. Duchi asked in 2012 whether $D_m\le W_m$ for $1\le m\le n$ (Duchi 2012, Eqs. (2)–(3)).

> $$\frac{(n-m)!}{n!}\sum_{\substack{i_1,\ldots,i_m\\\text{distinct}}}
>  \|A_{i_1}\cdots A_{i_m}\|_{\mathrm{op}}
>  \ \leq\ \frac{1}{n^m}\sum_{i_1,\ldots,i_m}
>  \|A_{i_1}\cdots A_{i_m}\|_{\mathrm{op}} .$$ Does this hold for all positive semidefinite matrices and $m\le n$? *[Duchi (2012), Eqs. (2)–(3)](https://proceedings.mlr.press/v23/duchi12/duchi12.pdf#page=1).*

# Related Work

Israel, Krahmer and Ward proved the inequality for $m\le3$, more generally for any unitarily invariant norm (Israel, Krahmer, and Ward 2016). Placing the norm *outside* the averages gives the separate Recht–Ré conjecture, refuted by Lai and Lim (Lai and Lim 2020). De Sa (De Sa 2020, sec. 2.3) refuted Duchi’s norm-inside-expectation conjecture using six projections and six factors. Georgiev et al. (Georgiev et al. 2025, Problem 6.47) included a fixed-parameter optimization problem. Liu (Liu 2026, Theorem 5.3, Corollary 5.4 and §6) gave path-Gram projection counterexamples and established the optimal leading exponential rate in unrestricted dimension. We record a variant with fixed balanced color classes and a smaller ambient dimension than Liu’s stated all-permutation implementation, not a new refutation or a new optimal rate.



**Theorem 1**. *There are twelve real orthogonal projections with $$\frac{W_{12}}{D_{12}}=\frac{50094036377}{61917364224}<1.$$ For every even $n\ge2$, there are $n$ real orthogonal projections with $D_n>0$ and $$\frac{n!}{n^n}\le \frac{W_n}{D_n}
     \le \frac{n!}{n^n}\exp(4\sqrt{2n}).$$*



# The construction

Let $n=2d$, divide the labels into two classes of size $d$, and take one real Euclidean block $\mathbb R^{n+1}$ for each undirected alternating Hamilton path on these labels. In the block for $h=(h_1,\ldots,h_n)$, set $u_{h_j}=(e_j+e_{j+1})/\sqrt2$; orientation of the path is arbitrary. Let $A_i$ be the direct sum of the rank-one projections $u_i u_i^{\mathsf T}$, one per block. In a block the norm of the product is the product of the absolute inner products at its successive steps. An identical step gives $1$, a step between neighbors on the path gives $1/2$, and every other step gives $0$.

There are $((n/2)!)^2$ such undirected paths: choose which color starts and order both colors, then identify the two orientations. Thus the literal dimension here is $(n+1)((n/2)!)^2$, compared with $n\,n!$ in Liu’s stated all-permutation family. Here only alternating distinct orders survive. This compares the stated implementations, not the least dimension needed for any counterexample.

Thus a word is nonzero exactly when its unequal consecutive pairs form a simple alternating path on the visited labels (including a one-vertex path). Indeed, these pairs form a connected graph, and any simple alternating path on a subset extends to an alternating Hamilton path: append all missing labels at one end, starting with the color opposite to that endpoint. The remaining counts are equal if the used path has even order, and otherwise there is exactly one more missing label of the required starting color. If the word is nonzero, its norm is $2^{-c}$ for $c$ color switches. Consequently the sum $S_{\mathrm{dist}}$ over distinct words is $H_n2^{1-n}$, where $H_n=2(d!)^2$ is the number of ordered alternating Hamilton paths.

# Recovering the known exponential rate

A word visiting $r=n-j$ labels has $r-1$ transitions to a new label and $j$ other transitions. Encode its path by consecutive integers, the starting vertex at $0$ and the first new transition to $+1$. Visited vertices always form an interval; at a subsequent new transition the outward neighbor is determined by the current endpoint. Each new transition has weight $1/2$. At any other transition, a stay has weight $1$ and each of at most two visited neighbors has weight $1/2$, so the total weight of these choices is at most $2$. For fixed positions of the $j$ non-new transitions, summing over encoded words gives weight at most $2^{-(r-1)}2^j$, before assigning labels. The number of assignments to the used interval is $$2(d)_{\lfloor r/2\rfloor}(d)_{\lceil r/2\rceil}
    =\frac{H_n}{\lfloor j/2\rfloor!\,\lceil j/2\rceil!},$$ where $(d)_k=d!/(d-k)!$. This holds also for $r=1$. The sum $S_{\mathrm{all}}$ over all words obeys $$\frac{S_{\mathrm{all}}}{S_{\mathrm{dist}}}
 \le \sum_{j=0}^{n-1}
 \binom{n-1}{j}\frac{4^j}{\lfloor j/2\rfloor!\,\lceil j/2\rceil!}
 \le \sum_{j\ge0}\frac{(8n)^j}{(j!)^2}
 \le e^{4\sqrt{2n}} .$$ For the last step retain the equal-index terms in the product of two exponential series for $e^{\sqrt{8n}}$. The lower bound follows because $S_{\mathrm{all}}$ includes $S_{\mathrm{dist}}$; the two averaging denominators are $n^n$ and $n!$. Stirling’s formula gives $\log(W_n/D_n)=-n+o(n)$. In particular no positive universal lower constant for $W_m/D_m$ exists. The lower bound $n!/n^n$ for $m=n$ holds for every family with $D_n>0$.

# Twelve projections

For $d=6$, scale all word norms by $2^{11}$ and put $V_k=\mathbf1^\mathsf T(2I+\operatorname{Adj}(P_k))^{11}\mathbf1$, where $P_k$ is a $k$-vertex path and $V_0=0$. The weight of walks covering all vertices of that path is $T_k=V_k-2V_{k-1}+V_{k-2}$ for $k\ge2$, by excluding walks missing either endpoint; $T_1=V_1$. For $k\ge2$ the number of possible support paths is $(6)_{\lfloor k/2\rfloor}(6)_{\lceil k/2\rceil}$; for $k=1$ it is twelve. Exact iteration starts with the all-ones vector, and replaces every coordinate by twice itself plus its two neighbors, with zeros beyond the endpoints. This gives $$\begin{split}
 (T_1,\ldots,T_{12})={}&(2048,350198,1434964,1340036,687008,269140,\\
 &85008,21252,4048,552,48,2).
 \end{split}$$ The two scaled sums are $15\,613\,725\,624$ and $1\,036\,800$. Dividing them by $12^{12}$ and $12!$, respectively, yields the stated rational ratio. This example does not assert that twelve is the minimum possible.

# AI Usage

OpenAI Dot developed the alternating-path variant, checked that it recovers the known exponential rate, and computed the twelve-matrix ratio using the integer walk recurrence shown above. The asymptotic proof does not use computational search.

# AI Reviewers

An independent review checked the exact Duchi formulation, the projection construction, the word count and rate estimate, and independently reproduced the twelve-matrix ratio. A subsequent source audit checked the priority and the distinctions from De Sa and Liu.





De Sa, Christopher. 2020. “Random Reshuffling Is Not Always Better.” In *Advances in Neural Information Processing Systems*. Vol. 33. <https://proceedings.neurips.cc/paper/2020/file/42299f06ee419aa5d9d07798b56779e2-Paper.pdf>.





Duchi, John C. 2012. “Commentary on Towards a Noncommutative Arithmetic-Geometric Mean Inequality by b. Recht and c. Ré.” In *Proceedings of the 25th Annual Conference on Learning Theory*, 23:11.25–27. JMLR Workshop and Conference Proceedings. <https://proceedings.mlr.press/v23/duchi12/duchi12.pdf>.





Georgiev, Bogdan, Javier Gómez-Serrano, Terence Tao, and Adam Zsolt Wagner. 2025. “Mathematical Exploration and Discovery at Scale.” <https://arxiv.org/html/2511.02864v3#S6.SS28>.





Israel, Arie, Felix Krahmer, and Rachel Ward. 2016. “An Arithmetic–Geometric Mean Inequality for Products of Three Matrices.” *Linear Algebra and Its Applications* 488: 1–12. <https://doi.org/10.1016/j.laa.2015.09.013>.





Lai, Zehua, and Lek-Heng Lim. 2020. “Recht–ré Noncommutative Arithmetic-Geometric Mean Conjecture Is False.” In *Proceedings of the 37th International Conference on Machine Learning*, 119:5608–17. Proceedings of Machine Learning Research. <https://proceedings.mlr.press/v119/lai20a.html>.





Liu, Zehua. 2026. “A Graph-Theoretic Approach to Matrix AM–GM: Counterexamples and Sharp Exponential Bounds.” <https://doi.org/10.48550/arXiv.2611.07649>.




