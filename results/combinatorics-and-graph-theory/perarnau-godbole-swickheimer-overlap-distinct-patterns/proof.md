# Proof

# Factorial overlap

Let $N_k\subset S_m$ comprise the permutations whose first and last $k$ entries have equal standardization. After Lemma 15 in [@perarnau], Perarnau conjectures the bound on normalized cardinality $|N_k|/m!\le1/k!$ (the displayed conjecture omits the normalization, whereas the preceding probability formula makes it explicit).

::: theorem
For $1\le k<m$, $|N_k|\le m!/k!$, with equality if and only if $2k\le m$.
:::

Write $d=m-k$. For $\pi\in N_k$, the partial injection $f(\pi_i)=\pi_{i+d}$ for $1\le i\le k$ is increasing. It consists of $d$ disjoint labeled directed paths of known lengths $L_j=1+\lfloor(m-j)/d\rfloor$, starting at $s_j=\pi_j$ for $1\le j\le d$. Each nonsingleton path is monotone since $f$ is increasing.

Across any cut between ranks $r$ and $r+1$, upward-crossing and downward-crossing edges cannot coexist: their preimages would be in the opposite order from their images. Thus all spanning paths have the same orientation. Define $$B_r=\sum_{j:s_j\le r}L_j-r,\qquad B_0=B_m=0.$$ Each increasing spanning path contributes its positive number of vertices to the right of the cut; each decreasing spanning path contributes minus its number to the left. Nonspanning paths contribute zero. Consequently $B_r=0$ exactly when no path spans the cut, and otherwise its sign determines the common orientation. Between consecutive zero cuts the sign cannot change: a positive-to-negative jump is impossible since $B$ decreases by at most one at each step. A negative-to-positive jump would require an increasing and a decreasing path whose closed rank hulls meet. Such paths cannot share an edge-crossing cut, and cannot meet solely at a common endpoint since their vertices are distinct.

Reconstruct each block between zero cuts from the tuple of starts. In a positive block scan ranks upward. At a marked start initialize the labeled path; insert its source at the tail of a queue if it has successors. At each unmarked rank the predecessor must be the earliest queued source, since otherwise its later successor would violate monotonicity of $f$. Remove that source, assign the current rank to its path, and append the current rank as a source if the known path length requires more vertices. In a negative block scan downward with the identical first-in-first-out rule. A singleton block is immediately determined. Thus the tuple of $d$ distinct labeled starts reconstructs the entire permutation; there are $(m)_d=m!/k!$ such tuples.

If $2k\le m$ the windows are disjoint and uniform independent patterns, giving equality as already observed in Lemma 15. If $2k>m$, some $L_j\ge3$. Put that path's start at rank two and all other starts above two. This gives $B_1=-1$ and $B_2=L_j-2>0$, an impossible jump. Hence the bound is strict.

# Sharp expectation

For a uniform permutation of $[n]$ write $X_k$ for its number of distinct consecutive length-$k$ patterns and $X=\sum_{k=1}^nX_k$. The two questions in [@gs Section 3] ask for a sharper expectation using actual overlap compatibility and concentration via the variance. Put $t_k=n-k+1$ and $K=\max\{k:k!\le n\}$.

::: theorem
As $n\to\infty$, $$\mathbb EX=\frac{n(n+1)}2-nK+O(n),\qquad
 \operatorname{Var}X=O(nK^2).$$ More precisely, $$\mathbb EX=\sum_{k=1}^n k!\bigl(1-e^{-t_k/k!}\bigr)+O(K^2).$$
:::

For any two length-$k$ windows, their probability of equal patterns is at most $1/k!$, by the first theorem on their union if overlapping, and independence if disjoint. Counting collisions gives $0\le t_k-\mathbb EX_k\le\binom{t_k}{2}/k!$. Also $X_k\le k!$. Thus the expected deficit for $k\le K$ is between $\sum_{k\le K}t_k-\sum_{k\le K}k!$ and $\sum_{k\le K}t_k$, both $nK+O(n)$; all larger lengths together contribute at most $\sum_{k>K}n^2/(2k!)=O(n)$. Stirling's formula gives $K\sim\log n/\log\log n$, establishing the sharp leading deficit.

For the refined result use the same Stein--Chen estimate as [@gs Eq. 9] for the number of windows with a fixed pattern $\sigma\in S_k$, of mean $\lambda=t_k/k!$. Its zero-count probability differs from $e^{-\lambda}$ by at most $(1-e^{-\lambda})(b_1+b_2)/\lambda$, where $b_1$ sums products of individual occurrence probabilities over overlapping neighborhoods (including self), and $b_2$ sums joint probabilities over distinct overlapping pairs. Sum over all $\sigma$: the $b_1$ sum is at most $t_k(2k-1)/k!$ and the $b_2$ sum is at most $2t_k(k-1)/k!$ by the factorial overlap bound. Therefore the total error for length $k$ is at most $4k\min(1,t_k/k!)$. Summing through $K$ costs $O(K^2)$ and the factorial tail costs $O(K)$, proving the refinement.

# Variance

Generate the random permutation by ranks of independent continuous $U_i$. Replacing $U_i$ changes at most $a\le k$ windows, so $|X_k-X'_k|\le a$. Let $Y,Y'$ count equal unordered pairs of windows involving at least one affected window, before and after replacement. If $C$ counts distinct patterns among unaffected windows, then $a-(X_k-C)\le Y$: process affected windows last, and charge each failed new pattern to a distinct equal pair involving an affected window. Similarly $a-(X'_k-C)\le Y'$. Hence $$|X_k-X'_k|^2\le a(Y+Y'),\qquad
 \mathbb EY,\mathbb EY'\le a(t_k-1)/k!.$$ Efron--Stein gives $\operatorname{Var}X_k\le nk^2\min(1/2,n/k!)$. Consequently the sum of standard deviations for $k>K$ is at most $n\sum_{k>K}k/\sqrt{k!}=O(\sqrt n K)$, using $(K+1)!>n$. The three lengths $K-2,K-1,K$ also have total standard deviation $O(\sqrt n K)$.

For $k\le K-3$, among $\lfloor n/k\rfloor$ disjoint windows the patterns are independent uniform. A union bound gives probability at most $k!\exp(-\lfloor n/k\rfloor/k!)$ that any pattern is absent. Since $n/(kk!)\ge cK^2$ in this range, the probability that any length up to $K-3$ lacks a pattern is at most $nK\exp(-c'K^2)$, smaller than any inverse power of $n$. Their total count agrees with the deterministic sum of factorials except on that event, so has variance $o(1)$ (deviation at most $nK$). Minkowski's inequality in $L^2$ for centered variables gives the stated variance of $X$. In particular the deficit divided by $nK$ tends to one in $L^2$.

#### Scope and prior.

The nonoverlapping equality, the fixed-pattern Stein--Chen argument and earlier $O(n\log n)$ deficit estimates are prior. The contribution is the overlapping factorial bound and its quantitative application to the two stated open questions; no sharp variance constant or central limit theorem for $X$ is claimed.

#### AI Usage.

OpenAI Dot constructed the shift-path encoding and expectation and variance estimates.

#### AI Reviewers.

Independent mathematical and primary-source review checked the overlap injection, equality case, occupancy and variance bounds.
