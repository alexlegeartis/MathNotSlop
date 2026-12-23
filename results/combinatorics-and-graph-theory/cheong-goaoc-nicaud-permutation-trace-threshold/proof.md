#### Original question.

Write $\phi_{\mathcal F}(m)=\max_{|X|=m}|\mathcal F|_X|$, where restriction keeps only the relative order of the labels in $X$. In the 2009 preprint conclusion (Cheong, Goaoc, and Nicaud 2009, sec. 4, p. 10), Cheong, Goaoc and Nicaud singled out the condition $\phi_{\mathcal F}(m)=m$ and asked whether it still implies $|\mathcal F|=O(n)$ when $m$ is large enough. Their preceding linear upper bound covers trace caps strictly below $2\lfloor m/2\rfloor$. The question is distinct from the full extremal Question 2 and from Raz’s exponential-bound question, addressed by Cibulka and Kynčl (Cibulka and Kynčl 2012).



**Theorem 1**. *Fix $m\geq6$, and put $b=\lfloor m/2\rfloor$. For all sufficiently large $n$, there exist families of permutations of $[n]$ of size $\Omega_m(n^{1+1/(b-1)})$ with maximum $m$-trace exactly $2b$, and families of that size with maximum $m$-trace exactly $m$.*





*Proof.* Partition $2N$ labels, $N=\lfloor n/2\rfloor$, into consecutive pairs. Keep all pairs in their fixed block order and, if present, put the leftover label last. A set $S\subseteq[N]$ specifies the permutation that reverses just the pairs indexed by $S$. Include $S=\varnothing$, all singletons, and the two-sets of a pair family $H$.

For a visible label set $X$, write $J$ for the indices of pairs entirely contained in $X$. A partly visible pair contributes no choice of order. The trace cardinality is exactly $$1+|J|+\left|H\cap\binom J2\right|.$$ Every $m$-set has $|J|\leq b$, and any given $b$-set of indices is realized by taking its $2b$ labels and an additional label if needed.

On $M=N-b$ indices choose a pair family with $\Omega_b(M^{1+1/(b-1)})$ pairs and no cycle of length $3,\ldots,b$. For completeness, choose each pair independently with probability $p=\tfrac12M^{-1+1/(b-1)}$. The expected pair count is $(1/4+o(1))M^{1+1/(b-1)}$; the expected number of cycles of length $\ell$ is at most $(Mp)^\ell/(2\ell)$. The sum over $3\leq\ell\leq b$ is bounded by $(2^{-b}/(2b)+o(1))M^{1+1/(b-1)}$. Deleting one pair from each short cycle still present therefore leaves a pair family of the required size in some realization.

On the remaining $b$ indices put a path with $b-1$ pairs. There are no pairs between the two parts. An induced pair family on at most $b$ indices is a forest; the reserved $b$-set has exactly $b-1$ pairs. Thus the maximum $m$-trace is $2b$. For odd $m=2b+1$, replace the reserved path by a $b$-cycle. Any set of at most $b$ indices is still a forest except the reserved set itself, which has exactly $b$ pairs. This gives maximum trace $m$. The path construction already gives exact trace $m$ for even $m$, and all retained two-sets specify distinct full permutations. ◻



#### Scope and prior work.

Cheong, Goaoc and Nicaud already used restrictions of adjacent-pair switches at the linear and exponential ends of their range; they also used empty/singleton/pair set systems in the set-trace problem. The new step is the many-pair support with no short cycle, which crosses their missing permutation threshold. Their $\phi_{\mathcal F}(m)<2\lfloor m/2\rfloor$ upper bound, together with the construction, gives the exact first superlinear cap, not the optimal exponent at that cap. For $m=4,5$, the same threshold $4$ already follows from all independent adjacent-pair switches. We refer to the dated preprint for the literal original formulation; the related journal article is (Cheong, Goaoc, and Nicaud 2013).

# AI Usage

OpenAI Dot found the sparse-support construction, verified the trace and parity accounting, and drafted the note.

# AI Reviewers

A separate OpenAI Dot review checked the exact preprint question, the visible-pair trace formula, short-cycle deletion, and the all-$m$ path and cycle witnesses.





Cheong, Otfried, Xavier Goaoc, and Cyril Nicaud. 2009. “Set Systems and Families of Permutations with Small Traces.” <https://arxiv.org/abs/0912.2979v1>.





———. 2013. “Set Systems and Families of Permutations with Small Traces.” *European Journal of Combinatorics* 34 (2): 229–39. <https://doi.org/10.1016/j.ejc.2012.06.007>.





Cibulka, Josef, and Jan Kynčl. 2012. “Tight Bounds on the Maximum Size of a Set of Permutations with Bounded VC-Dimension.” *Journal of Combinatorial Theory, Series A* 119 (7): 1461–78. <https://doi.org/10.1016/j.jcta.2012.04.004>.




