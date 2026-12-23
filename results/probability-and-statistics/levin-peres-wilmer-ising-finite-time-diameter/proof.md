# Original question

Set $$\bar d(t)=\max_{s,s'}\|P^t(s,\cdot)-P^t(s',\cdot)\|_{\mathrm{TV}}$$ for the uniform random-scan heat-bath transition matrix $P$. The final clause of Question 2 of Levin, Peres and Wilmer (Levin, Peres, and Wilmer 2009) asks whether, for fixed graph and fixed $t$,

> the distance $\bar d(t)$ is monotone increasing in the individual interaction strengths $J_{u,v}$. *[Levin, Peres and Wilmer, Chapter 23, Question 2, p. 299 (2009)](https://www.stat.berkeley.edu/~aldous/260-FMIE/Levin-Peres-Wilmer.pdf#page=315).*

The second edition (Levin and Peres 2017) repeats the question in §26.1. This is the stronger finite-time clause, not the preceding ones about spectral gap or homogeneous temperature.

# The witness

On vertices $0,\ldots,5$, use interaction strengths $J_{ij}=\tfrac12(\log 2)K_{ij}$, with $$\begin{array}{c|rrrrrrr}
ij&01&04&12&24&35&45&34\\ \hline
K_{ij}&5&1&4&4&7&1&a
\end{array}$$ and all other interactions zero. There is no external field. The graph is already connected for $a=0$. Let $\bar d_a$ denote the corresponding diameter. We show $$\bar d_4(3)<\bar d_0(3),\qquad \bar d_4(3)<\bar d_1(3).$$ The second inequality keeps the graph fixed and strictly increases an already positive coupling.

With spins $s_i\in\{-1,1\}$, let $s^i$ flip spin $i$ and let $H(s,i)=s_i\sum_j K_{ij}s_j$. The conditional ratio of the Gibbs weights of $s$ and $s^i$ is $2^{H(s,i)}$. Choosing the update site uniformly therefore gives $$P(s,s^i)=\frac{1}{6(1+2^{H(s,i)})},
 \qquad P(s,s)=1-\sum_i P(s,s^i).$$ All entries are rational. Let $D$ be the least common multiple of the reduced off-diagonal denominators and $B=DP$, a nonnegative integer matrix. Define $$L=\min_{s<s'}\sum_{y}\min\bigl\{(B^3)_{s,y},(B^3)_{s',y}\bigr\},$$ using bit order on the configurations. Total variation equals one minus probability overlap, so $1-\bar d_a(3)=L/D^3$. Exact integer arithmetic gives: $$\begin{array}{c|r|r}
 a & D & \lfloor10^{12}L/D^3\rfloor\\ \hline
 0&75173101380&24197157\\
 1&826904115180&19906149\\
 4&244775855574900&24498748
\end{array}$$ The unique minimizing pair in each row is the pair of constant-spin configurations. In particular $\bar d_0(3)-\bar d_4(3)>301590\cdot10^{-12}$ and $\bar d_1(3)-\bar d_4(3)>4592598\cdot10^{-12}$.

The accompanying `verify.js` starts with each row $e_s$, multiplies three times by $B$, checks row sums $D^3$, and computes the minimum overlap over all $\binom{64}{2}=2016$ pairs. It verifies both inequalities using only exact integers.

# Related work

Nacu (Nacu 2003) proves spectral-gap monotonicity for cycles. Pei (Pei 2026) gives a spectral-gap counterexample when a uniform external field is allowed. Neither result makes the zero-field finite-time comparison here. Our example does not determine the zero-field spectral-gap direction, nor the effect of scaling every interaction together.

# AI Usage

OpenAI Dot screened finite zero-field Ising chains and derived the six-vertex witness and exact integer certificate.

# AI Reviewers

An independent OpenAI research agent checked the source and recomputed all pairwise overlaps with a different integer normalization.





Levin, David A., and Yuval Peres. 2017. *Markov Chains and Mixing Times*. Second. American Mathematical Society. <https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf>.





Levin, David A., Yuval Peres, and Elizabeth L. Wilmer. 2009. *Markov Chains and Mixing Times*. American Mathematical Society. <https://www.stat.berkeley.edu/~aldous/260-FMIE/Levin-Peres-Wilmer.pdf>.





Nacu, Serban. 2003. “Glauber Dynamics on the Cycle Is Monotone.” *Probability Theory and Related Fields* 127: 177–85.





Pei, Yan Ru. 2026. “Coupling Monotonicity of the Glauber Spectral Gap Fails in a Uniform Field.” <https://doi.org/10.5281/zenodo.24993928>.




