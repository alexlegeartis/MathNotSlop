# Original question

Let $x_1,\dots,x_n$ be a real list with sum zero, $\sigma$ a uniform permutation of the labels, and $S_k=\sum_{i=1}^{k}x_{\sigma(i)}$. Pozdnyakov and Steele (Pozdnyakov and Steele 2013) proved that $\mathbb E\max_{1\le k\le n}(S_k/k)^2\le
(4/n)\sum_{i=1}^n x_i^2$ in their Max-Averages Inequality (10). They wrote:

> “we conjecture that the constant in (10) is best possible.” *[Pozdnyakov and Steele, Proposition 1, p. 133](https://faculty.wharton.upenn.edu/wp-content/uploads/2013/05/Steele_2013_Martingale_1.pdf#page=4) (Pozdnyakov and Steele 2013)*

The question appeared in the October 2012 preprint and in the 2013 journal article.



**Theorem 1**. *For each $n\ge2$, the best number $C_n$ in $$\mathbb E\max_{1\le k\le n}(S_k/k)^2
    \le \frac{C_n}{n}\sum_{i=1}^n x_i^2$$ is $$C_n=\frac{1}{n-1}\sum_{k=1}^{n-1}\frac{n-k}{k^2}.$$ Equality holds exactly for the zero list and permutations of $(a,-a,0,\dots,0)$, $a\ne0$. The constants $C_n$ increase to $\pi^2/6$, the best uniform constant. No nonzero finite list attains it.*



# Prefix averages and cycle averages

Let $M_+=\max_k S_k/k$ and $M_-=\max_k(-S_k/k)$. Both are nonnegative because $S_n=0$. Pathwise, $$\tag{1}
 \max_k(S_k/k)^2=\max(M_+^2,M_-^2)\le M_+^2+M_-^2.$$ For a permutation written as disjoint cycles, let $a_C$ be the mean of the entries whose labels belong to cycle $C$. The Bohnenblust–Spitzer correspondence (Steele 2002; Abramson and Pitman 2011) identifies the distribution of $M_+$ with that of $\max_C a_C$.

For completeness, first assume that no two disjoint nonempty sets of labels have equal averages. Center the cyclic list of each cycle at its own mean. Rotate it to start immediately after the largest centered cumulative sum among its cut positions, excluding the last cut, which duplicates the first. The largest sum is unique: a tie would give two disjoint complementary parts of the cycle with the same average. The rotated list has strictly negative centered proper prefix sums, so its walk lies strictly below the chord between its endpoints. Order these blocks by decreasing means and concatenate. The broken line through their endpoints is concave, is above the walk, and is minimal: every concave majorant lies above the chords between those endpoints, which are vertices of the walk. Conversely, cutting a word at the vertices of its least concave majorant recovers the cycles. The no-ties condition also excludes intermediate contacts with a chord. This gives a bijection from permutations in cycle notation to the $n!$ labelled words. In each word the largest prefix average is the first slope of its least concave majorant: all points lie below the line of this slope through the origin, and the first face endpoint attains it.

The excluded equalities are finitely many proper hyperplanes within the centered subspace. By approaching any centered list by generic centered lists, the distributional identity follows also with ties, since both sides are continuous functions on finite sample spaces.

# The bound and equality

The largest cycle mean is nonnegative, so its square is bounded by the sum of the squares of the positive cycle means. Apply this to $x$ and $-x$ separately, then use (1) to get $$\tag{2}
 \mathbb E\max_k(S_k/k)^2\le \mathbb E\sum_C a_C^2 .$$ This only combines expectations; no simultaneous cycle correspondence for the two signs is needed.

A particular $k$-subset is a cycle of a uniform permutation with probability $(k-1)!(n-k)!/n!=1/[k\binom nk]$. Let $A_k$ be a uniform $k$-subset and put $B=\sum_i x_i^2$. Its one- and two-label inclusion probabilities give $$\mathbb E\left(\frac1k\sum_{i\in A_k}x_i\right)^2
 =\frac{1}{k^2}\left(\frac{k}{n}B
         -\frac{k(k-1)}{n(n-1)}B\right)
 =\frac{(n-k)B}{n(n-1)k}.$$ Thus the right-hand side of (2) is $BC_n/n$.

For $(a,-a,0,\dots,0)$, let $J$ be the first position of a nonzero entry. The maximum absolute prefix average is $|a|/J$, and $\mathbb P(J=j)=(n-j)/\binom n2$ for $1\le j\le n-1$. Its expected square is exactly $2a^2C_n/n$.

Every other nonzero centered list has an ordering with prefix sums of both signs, making (1) strict with positive probability. If two opposite-sign entries have unequal magnitudes, put the smaller one first and the other second. Otherwise all nonzero magnitudes are equal, so there are equally many entries of each sign. If there are more than two nonzero entries, begin with a positive entry and then two negative entries. This proves the equality classification. Finally the coefficient of $k^{-2}$ in $C_n$ is $(n-k)/(n-1)$ when $k<n$, and zero otherwise. These coefficients increase to one, and each finite weighted sum is strictly smaller than $\sum_{k\ge1} k^{-2}=\pi^2/6$.

# Related Work

Pozdnyakov and Steele (Pozdnyakov and Steele 2013) use a reverse martingale and Doob’s inequality to obtain $4$. The sharp constant $4$ in the classical Hardy inequality is unaffected: it bounds a sum of squares, not the expected maximum over a uniform ordering. Steele (Steele 2002) described the Bohnenblust–Spitzer bijection and its concave-majorant applications; Abramson and Pitman (Abramson and Pitman 2011, sec. 2 and Theorem 1) treat exchangeable increments and explain the cycle structure. Our use is to combine the two one-sided squared maxima with the second moments of the cycle averages and to identify the lists attaining the resulting bound. Targeted searches of the literature through 2026 did not locate the same sharp constants.

# AI Usage

OpenAI Dot applied the classical cycle correspondence to the two signs, computed the finite-sample constant, and identified and proved the exact equality cases.

# AI Reviewers

A separate OpenAI research agent checked the original inequality and question, the rotation and inverse correspondence, the tie argument, the cycle second-moment calculation, and the equality classification. No Lean formalization is claimed.





Abramson, Josh, and Jim Pitman. 2011. “Concave Majorants of Random Walks and Related Poisson Processes.” *Combinatorics, Probability and Computing* 20 (5): 651–82. <https://doi.org/10.1017/S0963548311000307>.





Pozdnyakov, Vladimir, and J. Michael Steele. 2013. “A Systematic Martingale Construction with Applications to Permutation Inequalities.” *Journal of Mathematical Analysis and Applications* 407 (1): 130–40. <https://doi.org/10.1016/j.jmaa.2013.05.010>.





Steele, J. Michael. 2002. “The Bohnenblust–Spitzer Algorithm and Its Applications.” *Journal of Computational and Applied Mathematics* 142 (1): 235–49. <https://doi.org/10.1016/S0377-0427(01)00472-1>.




