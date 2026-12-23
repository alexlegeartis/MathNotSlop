# Original question

For a permutation pattern $\sigma$, let $P_\sigma(0,z)=\sum_{n\ge0}a_nz^n/n!$, where $a_n$ counts the permutations with no consecutive occurrence of $\sigma$. Set $\omega_\sigma(0,z)=1/P_\sigma(0,z)$. Elizalde and Noy (Elizalde and Noy 2012, Question 7.2, p. 373) ask:

> Is $\omega_\sigma(0,z)$ an entire function for every pattern $\sigma$?

# The pattern 341562

A marked cluster for this pattern is a permutation together with a nonempty list of marked occurrences. The first marked window begins at the first position, the last window ends at the last position, and consecutive marked windows overlap. Write $c_{n,r}$ for the number of clusters of length $n$ with $r$ marked windows.

If the start gap is $d$, the prefix and suffix of length $6-d$ of the pattern must standardize to the same permutation. The five pairs for $d=1,2,3,4,5$ are $$(23145,31452),\quad (2314,1342),\quad(231,231),\quad(12,21),
  \quad(1,1).$$ Thus every gap is $3$ or $5$. For any cluster, $n=6+\sum_{j=1}^{r-1} d_j$, so $n+r$ is odd.

The Goulden–Jackson cluster identity, in the form of (Elizalde and Noy 2012, Theorem 1.1), gives $$\omega_\sigma(0,z)=1-z-\sum_{n,r}(-1)^r c_{n,r}\frac{z^n}{n!}.$$ Indeed, give weight $(-1)^r$ to a permutation with $r$ marked occurrences. Summing over choices of marks cancels all permutations with any occurrence. Each marked permutation is a unique ordered sequence of uncovered single positions and maximal groups of overlapping marked windows. Distributing labels across those standardized components gives the reciprocal identity. The parity of $n+r$ then yields $$\omega_\sigma(0,-z)=1+z+C(z),
    \qquad C(z)=\sum_{n,r} c_{n,r}\frac{z^n}{n!}.$$ In particular, no terms of $C$ cancel.

For $j\ge0$, let $N=6+8j$. Repeat the period $(3,4,1,5,6,2,7,8)$ to length $N$. The six symbols starting at positions $1$ and $4$ modulo eight are $(3,4,1,5,6,2)$ and $(5,6,2,7,8,3)$, both with relative order $341562$. Mark these starts up to the last full window. The gaps alternate between $3$ and $5$, and the last marked start is $1+8j=N-5$.

Take $N$ independent uniforms on $(0,1)$. Require each to fall in the eighth of $(0,1)$ labeled by its periodic symbol. This event has probability $8^{-N}$. The rank permutation is uniform, and on this event the prescribed marks form a cluster, so $c_{N,2j+1}/N!\ge 8^{-N}$. Consequently $C$ has radius $R\le 8$. For a fixed gap list with $r$ windows, every other marked window is disjoint. The probability of these occurrences is at most $720^{-r/2}$. Summing over gap lists therefore gives $$C(z)\le\frac{z^6}{\sqrt{720}\,[1-(z^3+z^5)/\sqrt{720}]}$$ for real $z\ge0$ with $z^3+z^5<\sqrt{720}$. Hence $R>1$.

By the nonnegative coefficients and Pringsheim’s theorem, $R$ is a real singularity of $C$. Thus $-R$ is a nearest singularity of $\omega_\sigma(0,z)$. Ehrenborg’s meromorphic continuation (Ehrenborg 2014, Theorem 1.1 and Proposition 2.1) shows that the singularity is a pole, equivalently $P_\sigma(0,-R)=0$.

#### Related work.

Elizalde and Noy’s preceding example of a non-entire reciprocal uses $u=2$, which weights occurrences rather than avoiding them. Ehrenborg shows that zeros of the avoidance series are the only obstruction to an entire reciprocal. The obstruction here comes from a single unweighted pattern. We do not determine the pole’s location exactly.

#### AI Usage.

OpenAI Dot searched for an overlap pattern with odd start gaps and a repeating witness. It developed the sign, growth and analytic arguments. The proof checks the explicit pattern directly and does not rely on the search.

#### AI Reviewers.

A separate OpenAI agent independently checked the original scope, overlaps, cluster signs, radius estimates and the meromorphic continuation argument.





Ehrenborg, Richard. 2014. “On the Generating Function for Consecutively Weighted Permutations.” *European Journal of Combinatorics* 41: 262–65. <https://doi.org/10.1016/j.ejc.2014.05.001>.





Elizalde, Sergi, and Marc Noy. 2012. “Clusters, Generating Functions and Asymptotics for Consecutive Patterns in Permutations.” *Advances in Applied Mathematics* 49 (3–5): 351–74. <https://doi.org/10.1016/j.aam.2012.08.003>.




