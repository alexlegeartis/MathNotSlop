# Linear Dimension and Alphabet Size of Two-Block Factors

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

For every $3\le n\le k$ we construct a binary two-block factor of independent identically distributed inputs with minimal real linear dimension $n$ and minimal input alphabet size $k$. Even allowing randomized observations of transitions of a stationary Markov chain does not lower this state count. This answers a question of Drori. The construction uses a weighted cycle whose path probabilities telescope, so that only three frequencies of the cycle appear in the run probabilities.

## 1. Two notions of size

Write $[w]$ for the probability of the word $w$ in a stationary binary process. Its linear dimension is the least $n$ permitting a representation

$$
[w]=x^{\mathsf T}A_{w_1}\cdots A_{w_m}y
$$

with real $n$-by-$n$ matrices $A_0,A_1$ and vectors $x,y$, including the empty word. The matrices need not be nonnegative. A two-block factor of i.i.d. inputs has the form $X_i=f(U_i,U_{i+1})$ for independent identically distributed $U_i$. Drori [1, §5, p. 38] asked whether $n$ input states always suffice for such a process of linear dimension $n$.

**Theorem 1.** For all integers $3\le n\le k$ there is a stationary binary process of linear dimension $n$ that is a deterministic two-block factor of $k$-state i.i.d. inputs, but not even a randomized observation of the transitions of a stationary Markov chain on fewer than $k$ states.

Here randomization uses independent draws at the successive transitions, with the output law depending on the ordered pair of states, as in [1, §3.2]. The spectral obstruction to small positive realizations is classical; see Benvenuti and Farina [2] and [3, Example 7]. Our task is to realize it under the i.i.d. input constraint, with a deterministic binary output and prescribed values of both dimensions.

## 2. Construction and run probabilities

Let $t=n-3$, $d=k-t\ge3$ and $\theta=2\pi/d$. On a cycle indexed by $j\in\mathbb Z/d\mathbb Z$ put

$$
w_j=1+\tfrac12\cos(j\theta),\qquad
 \pi_j=q\,\frac{w_j}{w_{j-1}} .
$$

Adjoin $t$ further states of masses $b_\ell=q\,2^{-\ell}$, $1\le\ell\le t$, with $q>0$ chosen so the total mass is one. Draw i.i.d. inputs with these probabilities. Output one precisely on steps $j\to j+1$ of the cycle and on loops at the further states. This stationary process is one-dependent: the past through $i$ and the future from $i+2$ use disjoint sets of inputs.

Write $r_m=[1^m]$ for $m\ge0$, so $r_0=1$. The $m+1$ input probabilities on a path starting at $j$ telescope. Thus

$$
r_m=q^{m+1}\sum_j\frac{w_{j+m}}{w_{j-1}}+\sum_{\ell=1}^t b_\ell^{m+1}
 =q^{m+1}\big(C+D\cos((m+1)\theta)\big)+\sum_{\ell=1}^t b_\ell^{m+1}.
$$

Indeed $C=\sum_j 1/w_j$, the sine term vanishes by symmetry and

$$
D=\tfrac12\sum_j\frac{\cos(j\theta)}{w_j}=d-C<0
$$

by strict convexity of the reciprocal, since the $w_j$ have mean one and are not constant.

## 3. The two minimality arguments

*Proof of Theorem 1.* The sequence $r_m$ is a sum of $n$ exponentials with nonzero coefficients and distinct bases

$$
q,\quad q e^{i\theta},\quad q e^{-i\theta},\quad b_1,\ldots,b_t.
$$

Hence $(r_{i+j})_{0\le i,j<n}$ is nonsingular by the Vandermonde factorization. Any linear representation factors this matrix through its state space, so its dimension is at least $n$.

Conversely write $r_m=x^{\mathsf T}A^m y$ over the reals using the scalar blocks $q,b_1,\ldots,b_t$ and the two-dimensional block $qR_\theta$, where $R_\theta$ rotates by $\theta$. The corresponding scalar entries of $y$ can be taken equal to one and those of $x$ equal to $qC,b_1,\ldots,b_t$; use $y=R_\theta e_1$, $x=qD e_1$ on the rotation block. Set $A_1=A$, $A_0=yx^{\mathsf T}-A$. This gives every word probability: expand each zero as an unspecified site minus a one. Each unspecified site separates successive runs by independence, exactly as insertion of $yx^{\mathsf T}$ splits the matrix product. Empty runs cost $x^{\mathsf T}y=r_0=1$.

Now consider any finite stationary Markov realization as in the theorem. Discard states of stationary probability zero. Write $p$ for the strictly positive stationary row and $M$ for the entrywise product of the transition matrix and the conditional probabilities of output one. Then $M\ge0$ and $r_m=pM^m\mathbf1$. The characteristic polynomial of $M$ gives a recurrence for $r_m$, so each listed base is an eigenvalue by linear independence of the exponentials. Moreover $r_m=O(q^m)$ implies $(M^m)_{ij}\le r_m/p_i=O(q^m)$.

For completeness, put $P=M/q$ and take $Pz=\lambda z$ with $\lambda=e^{i\theta}$ and $z\ne0$. The vectors $P^m|z|$ increase coordinatewise since $P|z|\ge|Pz|=|z|$; bounded powers give a limit $h\ge |z|$ with $Ph=h$. On the indices with $h_i>0$, the matrix $Q_{ij}=P_{ij}h_j/h_i$ is stochastic. Its eigenvalues are eigenvalues of $P$: the zero set of $h$ has no outgoing edge to its complement, so this is a diagonal similarity of a diagonal block.

The vector $u_i=z_i/h_i$ satisfies $Qu=\lambda u$. The nonempty set of indices maximizing $|u_i|$ has no outgoing edges, and every transition inside it satisfies $u_j=\lambda u_i$, by equality in the triangle inequality. Hence on this diagonal block the vectors $(u_i^a)_i$ give eigenvalues $\lambda^a$ for $0\le a<d$. Thus $M$ has at least $d$ distinct eigenvalues of modulus $q$, in addition to the $t$ distinct $b_\ell<q$. It must have at least $d+t=k$ states. □

**AI usage.** OpenAI Dot developed the construction and drafted this note.

## References

1. Y. Drori. [On a Class of One-Dependent Processes and Two-Block Factors of Markov Chains](https://www.researchgate.net/publication/305388128_On_a_Class_of_One-Dependent_Processes_and_Two-Block_Factors_of_Markov_Chains). M.Sc. thesis, Tel Aviv University, 2005, pp. 15–17, 38.

2. L. Benvenuti and L. Farina. [An example of how positivity may force realizations of large dimension](https://doi.org/10.1016/S0167-6911(98)00098-X). Systems Control Lett. 36 (1999), 261–266.

3. L. Benvenuti and L. Farina. [A tutorial on the positive realization problem](https://doi.org/10.1109/TAC.2004.826715). IEEE Trans. Automat. Control 49 (2004), 651–664.
