::: slopquestion
We have $|S_n(\tau)|\leq |S_n(\mathrm{id}_k)|$ for all Hertzsprung patterns $\tau\in S_k$ and all natural numbers $n$.
:::

A Hertzsprung occurrence is a string of consecutive positions whose entries are a consecutive interval of values in the prescribed relative order. Write $V(\tau)=|S_n(\tau)|$ and $\uparrow=12\cdots k$.

::: theorem
**Theorem 1**. *For every positive $k$ and nonnegative $n$, $V(\tau)\le V(\uparrow)$ for every $\tau\in S_k$. When $n>k$, equality holds precisely for the increasing and decreasing patterns. When $n\le k$, all counts coincide.*
:::

::: proof
*Proof.* If $n<k$, all permutations avoid every pattern of length $k$; if $n=k$, exactly one permutation contains each given pattern. Reversing the permutation exchanges increasing and decreasing patterns, and for $k=1,2$ no nonmonotone patterns exist. Assume henceforth $k\ge3$, $n>k$, and set $N=n-k+1\ge2$.

For each $1\le i\le N$, let $A_i(\tau)$ be the permutations in which the interval of values $[i,i+k-1]$ occurs as a contiguous block in order $\tau$. For $r\ge1$ set $$S_r(\tau)=\sum_{1\le i_1<\cdots<i_r\le N}
|A_{i_1}(\tau)\cap\cdots\cap A_{i_r}(\tau)|.$$ Contraction of one prescribed block gives $S_1(\tau)=NN!$, independent of $\tau$.

#### Second-order deficit.

For two events with indices $i,i+d$, if $d\ge k$ the value intervals are disjoint, giving exactly $(N-k+1)!$ permutations by contracting two independent blocks. If $d<k$, their $k-d$ common values must occupy precisely the common positions of the two consecutive blocks. Hence the block starts differ by $+d$ or $-d$. The prescribed positions of any one common value within both blocks determine the shift uniquely. The events are either incompatible or specify one ordered contiguous block of length $k+d$, giving exactly $(N-d)!$ permutations. Every such pair is compatible in the increasing pattern, so each pair contributes at least as much to $S_2(\uparrow)$ as to $S_2(\tau)$.

For $d=1$, if both events occur, write $q=\tau^{-1}$. The common values force $q(v+1)-q(v)$ to equal one fixed sign $\pm1$, for every $1\le v<k$. Thus $\tau$ is monotone. All $N-1$ pairs with $d=1$ are incompatible for a nonmonotone $\tau$, whereas each contributes $(N-1)!$ for $\uparrow$. Therefore $$S_2(\uparrow)-S_2(\tau)\ge D:=(N-1)(N-1)!.$$

#### Third-order bound.

For increasing patterns indexed by $i,i+a,i+a+b$, with $a,b\ge1$ and $a+b\le N-1$, overlapping value intervals merge into a single increasing block. After the first contraction there are $N$ units. Each additional interval reduces the unit count by its gap if it overlaps, and by $k-1$ otherwise. Permuting these distinct units and expanding them is bijective, so their intersection has exactly $$\bigl(N-\min(a,k-1)-\min(b,k-1)\bigr)!$$ elements. The argument is at least one, since $a+b\le N-1$. Because $k\ge3$, this factorial is at most that for $k=3$. Summing over the gap pairs with multiplicity $N-a-b$, partition into both gaps equal to 1, exactly one gap equal to 1, and both gaps at least 2. For $N\ge5$ this gives $$\begin{split}
 S_3(\uparrow)\le {}&(N-2)(N-2)!\\
 &+(N-3)(N-2)(N-3)!\\
 &+\binom{N-2}{3}(N-4)!.
\end{split}$$ Indeed, the second multiplicity is $2\sum_{b=2}^{N-2}(N-1-b)=(N-3)(N-2)$. The last counts triples with adjacent differences at least 2, by shifting the second and third indices down by 1 and 2, respectively. Dividing by $D$, $$\frac{S_3(\uparrow)}{D}
 \le\frac{(N-2)+(N-3)+(N-4)/6}{(N-1)^2}<1.$$ The last inequality holds because the numerator is less than $3(N-1)$ whereas the denominator is at least $4(N-1)$. For $N=2,3,4$, the same gap count (omitting absent terms) gives the upper bounds $0,1,6$, respectively, below $D=1,4,18$.

#### Bonferroni conclusion.

The second and third Bonferroni bounds give $$V(\tau)\le n!-S_1+S_2(\tau),\qquad
 V(\uparrow)\ge n!-S_1+S_2(\uparrow)-S_3(\uparrow).$$ Thus for nonmonotone $\tau$, $$V(\uparrow)-V(\tau)\ge D-S_3(\uparrow)>0.$$ ◻
:::

# Related work and scope {#related-work-and-scope .unnumbered}

Bóna [@bona] proved the inequality for non-self-overlapping patterns. Claesson [@claesson] stated the unrestricted inequality as Conjecture 3.13 after using cluster enumeration to gather evidence. The proof above compares only occurrence pairs and triples, including self-overlapping nonmonotone patterns. The distinct Wilf-class conjecture 3.12 and mesh-pattern conjecture 3.14 are not addressed. Classical and consecutive-only avoidance are different notions.

An exhaustive sanity check over permutations of lengths one through eight and every pattern length verified all comparisons, strictness, and exact increasing-pattern pair and triple sums. The proof is independent of this diagnostic. Searches of the source literature, current MathNotSlop catalogue, full Left to Solve, VibeMathed, Eve archives, and indexed AI research trackers found no exact general earlier solution; these searches are not a guarantee of absolute priority.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the proof, checked the primary sources and literature, performed the exact small-order sanity check, and drafted the note. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the original unrestricted comparison, unique compatible pair overlaps, triple-intersection sum, Bonferroni bounds and strictness.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
