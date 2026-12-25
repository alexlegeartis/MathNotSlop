For a word $u$ let $|u|_v$ count overlapping occurrences of $v$. The $r$-profile lists these counts for all words $v$ of lengths $1$ to $r$. Let $P_r(n)$ count distinct such profiles among length-$n$ factors of a fixed infinite word, and let $p(n)$ count the factors themselves. A word is $r$-abelian periodic if it is a concatenation of nonempty blocks of equal length and identical $r$-profiles.

At Fields in 2013, Karhumäki, Saarela and Zamboni asked (Fields Institute Workshop on Challenges in Combinatorics on Words 2013, sec. 15):

> Let $k\ge2$ and let $w$ be an infinite $(k-1)$-abelian periodic word. How high can the $k$-abelian complexity of $w$ be? *[Fields workshop (2013), §15](https://www.fields.utoronto.ca/programs/scientific/12-13/words/OpenProblemList.pdf#page=8)*

They also asked how large ordinary factor complexity can be when every finite-level $P_r$ is bounded. We answer that question at the level of exponential growth rates. The first question concerns the growth of a *fixed* word: if the word could change with $n$, an ordinary periodic word could contain every length-$n$ factor, by repeating a block that contains all of them.



**Priority correction (December 25, 2026).** The sharp exponent in the first question was already proved by [Cassaigne, Karhumäki and Saarela (2017), Theorems 6.1–6.2 and Corollary 6.3](https://amsaar.gitlab.io/articles/cakasa17ejc.pdf#page=10). In their Theorem 6.2 take N₁=…=Nₖ₋₁=0 and Nₖ=D. Since Mₖ₋₁=1, the criterion following equation (5) shows that the images of single letters under their uniform morphism h are all (k−1)-abelian equivalent. Their witness is therefore periodic in the precise Fields sense. Theorem 1 below is an alternative Euler-circuit proof, not a new resolution.

**Theorem 1**. *Fix $m\ge2$, $k\ge2$, and $D=m^{k-2}(m-1)^2$. On an $m$-letter alphabet every $(k-1)$-abelian periodic word satisfies $P_k(n)=O(n^D)$, with the constant allowed to depend on the word. One such word has $P_k(n)=\Theta(n^D)$. The upper bound also holds when $P_{k-1}$ is bounded.*



#### Boundaries and marginals.

For a word $v$ shorter than $u$, the identity $$|u|_v=\sum_a |u|_{va}+\mathbf{1}_{\{v\text{ is a suffix of }u\}}$$ and its left-extension analogue determine the prefix and suffix of length $r-1$ from the $r$-profile. If the blocks have length less than $r$, the profile determines the entire block. Otherwise these common boundaries fix all length-at-most-$r$ counts crossing a join. A factor consists of complete blocks and at most two partial blocks. At a fixed length, the number of complete blocks has at most two possible values, and the partial-block contributions take only finitely many values independent of the length. Thus $r$-abelian periodicity implies bounded $P_r$.

Now fix a $(k-1)$-profile and the length-$(k-1)$ prefix and suffix of a factor $u$. For each middle word $t$ of length $k-2$, form the $m$-by-$m$ matrix $X^t_{a,b}=|u|_{atb}$. Its row and column sums are fixed by the boundary identities. Such a matrix is determined by its $(m-1)$-by-$(m-1)$ corner. Each of those entries takes at most $n+1$ values. There are $m^{k-2}$ matrices, and the fixed data have only $O(1)$ possibilities. This gives the upper bound.

#### Independent perturbations.

Give every $k$-word multiplicity $2$ as a directed edge from its length-$(k-1)$ prefix to its length-$(k-1)$ suffix. Fix one letter $0$. For each $t$ and each $a,b\ne0$, perturb the corresponding matrix by adding $1$ at $atb$ and $0t0$, and subtracting $1$ at $at0$ and $0tb$. These $D$ vectors are independent, as each has its own entry $atb$ with $a,b\ne0$. All preserve the row and column sums. The baseline and its $D$ singly perturbed directed multigraphs are positive on every edge and balanced at every vertex, so each has an Euler circuit rooted at $0^{k-1}$.

Read a circuit as its initial overlap followed by the last letter of each edge. This gives $D+1$ block types of the same length $L$, each having common prefix and suffix $0^{k-1}$. The edge counts are their exact $k$-word counts. The common vertex outdegrees count the $(k-1)$-words, with one additional terminal overlap; applying the boundary identities gives common counts at all shorter lengths.

Concatenate the types according to an infinite type word containing every finite type string. A length $n=qL+s$ factor can then be chosen as any $q$ complete blocks followed by the first $s$ letters of the baseline block. The internal counts differ by the sum of the chosen perturbations, while all crossing counts are fixed by the common boundaries. Thus the $\binom{q+D}{D}$ multiplicity vectors of the $D+1$ types give that many distinct $k$-profiles. This proves sharpness.



**Theorem 2**. *On an $m$-letter alphabet the set of entropy rates $\lim_{n\to\infty} n^{-1}\log p(n)$ of words with bounded $P_r$ for every finite $r$ is $[0,\log m)$. Every rate in this interval is attained by a uniformly recurrent word that is $r$-abelian periodic for every $r$.*



# Related Work

Espinoza, Popoli and Stipulanti proved that factor-balanced words can have positive entropy and asked about the possible exponential growth (Espinoza, Popoli, and Stipulanti 2026, Theorem 1.5 and Question 2.3). Bounded $P_r$ for every $r$ is equivalent to factor-balance: sliding a length-$n$ window changes any one factor count by at most one, and finitely many bounded count ranges give a bounded number of profiles. We use equal-multiplicity multilayer libraries and Stirling estimates, as in their §7.3, and select the library sizes to obtain an exact rate. The first question was answered by Cassaigne–Karhumäki–Saarela (2017), cited above. [Note 826](https://mathnotslop.github.io/notes/karhumaki-saarela-zamboni-factor-balanced-entropy/) gives a different common-prefix dictionary proof of the same entropy spectrum as Theorem 2. The entropy result counts once for the second 2013 Fields question, with the 2026 growth-rate formulation noted as a restatement. This does not prescribe the entire factor-complexity function.

# Library construction

Fix $0<h<\log m$. Start with the library $W_0$ of letters and a chosen $x_0\in W_0$. Maintain a library $W_i$ of $R_i$ blocks of length $L_i\ge i+1$ with a common $i$-profile and common first and last $i$ letters. Let $h_i=L_i^{-1}\log R_i>h$ and choose $x_i\in W_i$. The next candidates concatenate $t$ copies of every $W_i$ type in any order, with $x_i$ as both first and last block. Their number and length are $$\frac{(tR_i-2)!}{(t-2)!(t!)^{R_i-1}},\qquad L_{i+1}=tR_iL_i.$$ Fixed multiplicities give the same internal counts up to length $i+1$, and the common boundaries fix all crossing counts. The fixed outer blocks also give common first and last $i+1$ letters. The candidates’ logarithmic count per letter tends to $h_i$ as $t\to\infty$. Retain a subset of size $\lceil \exp((h+\delta_i)L_{i+1})\rceil$, where $0<\delta_i<\min\{(h_i-h)/4,1/(i+1)\}$ and $t$ is sufficiently large. Then $h<h_{i+1}\le h+2\delta_i$, so $h_i\to h$.

Choose $x_{i+1}$ from the retained library. The nested prefixes $x_i$ have a limit $w$ with an aligned $W_i$ decomposition at each level. Every member of $W_i$ occurs in every $W_{i+1}$ block, giving uniform recurrence. Because $p$ is submultiplicative its logarithmic rate exists. The inequalities $$p(L_i)\ge R_i,\qquad
 p(n)\le L_iR_i^{\lceil n/L_i\rceil+1}$$ give respectively rate at least $\lim h_i=h$ and at most every $h_i$. An ordinary periodic word gives rate zero. Finally, bounded $P_1$ implies that some word of a fixed length $d$ is absent, since having all words of length $d$ would give at least $d+1$ different count vectors. Splitting a factor into disjoint $d$-blocks then yields $p(n)\le m^{d-1}(m^d-1)^{\lfloor n/d\rfloor}$, excluding rate $\log m$.

# AI Usage

An OpenAI research agent derived the fixed-margin upper bound, the independent Euler-circuit construction, and the exact tuning of the nested libraries. No finite search is needed for either proof.

# AI Reviewers

A separate OpenAI research agent independently checked both proofs and their scope. A further independent OpenAI Dot review verified the CKS priority, its periodic witness and the overlap with Note 826.





Espinoza, Bastian, Pierre Popoli, and Manon Stipulanti. 2026. “Factor-Balancedness, Linear Recurrence, and Factor Complexity.” arXiv:2602.03746. <https://arxiv.org/abs/2602.03746>.





Fields Institute Workshop on Challenges in Combinatorics on Words. 2013. “Open Problems.” <https://www.fields.utoronto.ca/programs/scientific/12-13/words/OpenProblemList.pdf>.






Cassaigne, Julien, Juhani Karhumäki, and Aleksi Saarela. 2017. “On growth and fluctuation of k-abelian complexity.” European Journal of Combinatorics 65, 92–105. <https://doi.org/10.1016/j.ejc.2017.05.006>.
