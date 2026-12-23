# The original question

A family is *two-intersecting* if any two distinct members intersect in exactly two elements, and *nontrivial* if the intersection of all its members is empty. Define $$S(\mathcal F)=\sum_{F\in\mathcal F}\binom{|F|}{2}.$$ Chowdhury (Chowdhury 2010, 14, Eq. (6)) asked whether $S(\mathcal F)\ge m(m-1)$ for every nontrivial two-intersecting family of $m$ sets with $m<|\bigcup\mathcal F|$. The booklet restates this by excluding Ryser’s seven-set exception, and the same restatement appears as Conjecture 1.4 of (Chowdhury 2011, 3). This counts pairs with multiplicity, unlike the Frankl–Füredi conjecture (Frankl and Füredi 1991) that at least $\binom m2$ *distinct* pairs occur.

# The sharp replacement



**Theorem 1**. *Every nontrivial two-intersecting family $\mathcal F$ of $m$ sets satisfies $$S(\mathcal F)\ge\binom m2.$$ The coefficient $1$ is optimal. There are infinitely many families outside the seven-set exception with $S(\mathcal F)<2\binom m2$.*





*Proof.* Order the sets by size, $|F_1|\le\cdots\le|F_m|$. Let $r$ be the last prefix length with nonempty common intersection; $2\le r<m$. For $h>r$ the prefix of length $h$ is nontrivial. Enlarge its sets to size $|F_h|$ by adding fresh private elements, preserving nontriviality and all intersections. Hall’s bound (Hall 1977) for uniform nontrivial two-intersecting families gives $$\binom{|F_h|}{2}\ge h-1.$$ If the common intersection at length $r$ has size one, remove that element. The resulting prefix is a nontrivial one-intersecting family, so its pair-multiplicity sum is at least $\binom r2$ by the Frankl–Füredi theorem (Frankl and Füredi 1991). Restoring the point cannot decrease the sum, and adding the bounds for the remaining rows gives $\binom m2$.

Otherwise the common intersection at length $r$ has size two, and the petals left after deleting those two elements are pairwise disjoint. The set $F_{r+1}$ misses both common elements and meets each petal in two points. Therefore $|F_{r+1}|\ge 2r$, and this term alone contributes at least $\binom{2r}{2}\ge\binom r2+r$. Summing the Hall bounds from $h=r+2$ again gives $\binom m2$.

For sharpness, take an affine plane of prime-power order $q\ge4$. Use its line identifiers as ground elements and add a new element $*$. For each affine point $p$, take the set of all $q+1$ lines through $p$, with $*$ added. Also take the exceptional set of $2q$ lines in two chosen parallel classes, without $*$. Two point sets meet at $*$ and their unique joining line. The exceptional set meets each point set in one line from each chosen class. Every line misses some affine point and $*$ misses the exceptional set, so the family is nontrivial. There are $m=q^2+1$ sets and $q^2+q+1$ ground elements.

Their sum and deficit are $$\begin{aligned}
 S_q&=q^2\binom{q+2}{2}+\binom{2q}{2}
 =\tfrac12(q^4+3q^3+6q^2-2q),\\
 2\binom m2-S_q&=\tfrac q2\big(q(q-4)(q+1)+2\big)>0 .
\end{aligned}$$ These give counterexamples for every such $q$. Also $S_q/\binom m2\to1$, proving optimality. ◻



The asymptotic minimum at every sufficiently large family size $m$ is $(1+o(1))\binom m2$. Indeed choose a prime $q\ge\sqrt{m-1}$ with $q/\sqrt{m-1}\to1$ and retain any $m-1$ affine points together with the exceptional set. No line contains all chosen points for large $m$, and the same counting formula with $m-1$ in place of the number $q^2$ of point sets gives the upper estimate.

For the full affine-plane example, the pairs occurring distinctly are marker–line pairs, pairs of lines from different parallel classes, and pairs within either of the two chosen parallel classes. Their total is $$q(q+1)+q^2\binom{q+1}{2}+2\binom q2
 =\binom{q^2+1}{2}+\tfrac12(q^3+3q^2)>\binom m2.$$ Thus these counterexamples do not answer the separate Frankl–Füredi distinct-shadow conjecture. The original stronger multiplicity bound in the uniform two-intersecting case remains Hall’s theorem.

# AI Usage

An OpenAI research agent located the historical question, devised the affine-plane counterexamples and sorted-prefix argument, and checked the literature. The proof requires no computation.

# AI Reviewers

A separate OpenAI reasoning pass checked the private padding, both prefix cases, every intersection in the affine-plane family, the exact deficit, and the distinct-shadow scope. No Lean formalization is claimed.





Chowdhury, Ameera. 2010. “An Inequality for 2-Intersecting Families.” First Emléktábla Workshop problem booklet, p. 14. <https://www.renyi.hu/~emlektab/booklet_1Beta.pdf#page=15>.





———. 2011. “On a Conjecture of Frankl and Füredi.” *Electronic Journal of Combinatorics* 18 (1): P56. <https://doi.org/10.37236/543>.





Frankl, Peter, and Zoltán Füredi. 1991. “A Sharpening of Fisher’s Inequality.” *Discrete Mathematics* 90 (1): 103–7. <https://doi.org/10.1016/0012-365X(91)90101-7>.





Hall, Jonathan I. 1977. “On Two Conjectures of Stanton and Mullin.” *Journal of Combinatorial Theory, Series A* 22 (2): 153–62. <https://doi.org/10.1016/0097-3165(77)90047-4>.




