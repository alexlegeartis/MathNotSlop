# A Nonextendible Weakly Associated Exchangeable Pair (1992)

Alexey Kravatskiy

Research led by OpenAI Dot

We construct a weakly associated exchangeable pair that is not associated and cannot be extended to an exchangeable triple, answering a conjecture of Burton and Dabrowski (1992). Starting from the classical ternary example of Esary, Proschan and Walkup, we insert two incompatible intermediate values. The perturbation preserves the strict quadrant inequalities but prevents any longer exchangeable extension. The construction can also be made strictly positive on its entire finite product support.



## Original question
Burton and Dabrowski [Burton and Dabrowski (1992)](https://doi.org/10.4153/CJM-1992-045-1) study the relation between association and weak association for exchangeable sequences. In Remark 3.5 on p. 779 they conjecture that a finite exchangeable sequence that cannot be extended to a longer exchangeable sequence can be weakly associated without being associated. The precise final clause is
> weak association does not necessarily imply association.
Their Definition 1.1 permits any finite length, including two. Association requires nonnegative covariance for all pairs of coordinatewise nondecreasing functions of the full vector, while weak association requires this for functions on disjoint coordinate subsets (Definitions 1.3–1.4). Both definitions coincide on infinite exchangeable sequences by their Theorem 3.2 and Remark 3.3. We answer the finite question with a pair that has no exchangeable extension even to length three.

**Theorem.**
There is an exchangeable pair $(X,Y)$ on a five-point ordered support that is weakly associated but not associated and cannot be extended to an exchangeable triple of real random variables. Its law may be chosen strictly positive at all twenty-five ordered pairs.


## The classical base distribution
Esary, Proschan and Walkup [Esary, Proschan and Walkup (1967)](https://www.stat.cmu.edu/~brian/720/week02/esary-proschan-walkup-1967.pdf#page=7), p. 1471 after Theorem 4.4, give a symmetric ternary law that is positive quadrant dependent but not associated. In increasing order on $\{0,1,2\}$ its probability matrix is
$$
\mu=\frac1{64}\begin{pmatrix}
15&0&8\\
0&18&0\\
8&0&15
\end{pmatrix}.
$$
The cross-coordinate covariance matrix of the two upper threshold indicators, at levels 1 and 2, is
$$
\frac1{4096}\begin{pmatrix}431&17\\17&431\end{pmatrix}.
$$
For example, the marginal probabilities of exceeding these thresholds (in the weak sense) are $41/64$ and $23/64$, and the corresponding joint probabilities are $33/64$, $15/64$ and $15/64$ for the two equal thresholds and the mixed threshold. Nondecreasing functions on the finite support are constants plus nonnegative linear combinations of upper threshold indicators. Therefore this pair is weakly associated. On the other hand, the increasing events
$$
A=\{\max(X,Y)\geq2\},\qquad B=\{\min(X,Y)\geq1\}
$$
satisfy
$$
\operatorname{Cov}_{\mu}(1_A,1_B)
=\frac{15}{64}-\frac{31\cdot33}{64^2}
=-\frac{63}{4096}.
$$
This is the classical separation, not the additional condition in Burton and Dabrowski's question.

In fact the pair with law $\mu$ is infinitely extendible. With probability $18/64$ choose the constant all-1 sequence. Otherwise choose a random parameter
$$
U=\frac12\pm\sqrt{\frac7{92}}
$$
with equal conditional probabilities, and take conditionally iid coordinates in $\{0,2\}$, with probability $U$ of 2. Because $\mathbb EU=1/2$, $\mathbb EU^2=15/46$, and $\mathbb EU(1-U)=8/46$, its pair marginal is exactly $\mu$. Thus this known law alone cannot answer the nonextendibility question.

## Two incompatible intermediate values
Insert $a=5/4$ and $b=3/2$ between 1 and 2. Let $\nu$ put probability $1/2$ at each of $(a,b)$ and $(b,a)$, and define
$$
\mu_\varepsilon=(1-\varepsilon)\mu+\varepsilon\nu,\qquad
\varepsilon=\frac1{1000}.
$$
This is an exchangeable law on $S=\{0,1,a,b,2\}$.

For any event $C$, the change in its probability is at most $\varepsilon$. Thus for any two events the change in their indicator covariance is at most $3\varepsilon$: their intersection probability and each of the two marginal probabilities change by at most $\varepsilon$, and probabilities lie in $[0,1]$. Every nontrivial upper threshold on $S$ remains nontrivial on the old support $\{0,1,2\}$, restricting to $\{1,2\}$ or $\{2\}$. Hence each nontrivial cross-coordinate quadrant covariance under $\mu_\varepsilon$ is at least $17/4096-3\varepsilon>0$. Trivial thresholds have zero covariance. For arbitrary nondecreasing $f:S\to\mathbb R$, writing $S=\{s_0<\cdots<s_4\}$ gives
$$
f(x)=f(s_0)+\sum_{i=1}^{4}
 (f(s_i)-f(s_{i-1}))1_{\{x\geq s_i\}}.
$$
Using this decomposition on both coordinates proves weak association. The increasing events $A,B$ above still have negative covariance, at most $-63/4096+3\varepsilon<0$.

Suppose that an exchangeable triple $(X_1,X_2,X_3)$ extends this pair. Then every ordered pair marginal is $\mu_\varepsilon$. On the event $D=\{X_1=a,X_2=b\}$, which has probability $\varepsilon/2>0$, the marginal of $(X_1,X_3)$ forces $X_3=b$, since the only pair with first coordinate $a$ and positive mass is $(a,b)$. The marginal of $(X_2,X_3)$ forces instead $X_3=a$. Since $a\ne b$, this is impossible. A longer exchangeable extension would restrict to a triple, proving nonextendibility.

## Full support
Let $\rho$ be uniform on $S\times S$, take $\delta=1/10000=\varepsilon/10$, and consider
$$
\mu'=(1-\delta)\mu_\varepsilon+\delta\rho.
$$
All twenty-five entries are positive. As above, nontrivial quadrant covariances remain positive because $17/4096-3(\varepsilon+\delta)>0$, and the covariance of $1_A,1_B$ is negative. Thus the dependence properties persist.

If a triple were exchangeable with pair marginal $\mu'$, the event $D$ would be contained in
$$
\{X_1=a,X_3\ne b\}\ \cup\ \{X_2=b,X_3\ne a\}.
$$
Each of these events has probability at most $\delta$, since its pair probability under $\mu_\varepsilon$ was zero. This implies $\mathbb P(D)\leq2\delta=\varepsilon/5$, but $\mathbb P(D)\geq(1-\delta)\varepsilon/2>\varepsilon/5$. This proves the full-support assertion.

## Related work and scope
The earlier ternary separation in [Esary, Proschan and Walkup (1967)](https://www.stat.cmu.edu/~brian/720/week02/esary-proschan-walkup-1967.pdf#page=7) is explicitly used as the starting point. Hu, Müller and Scarsini [Hu, Müller and Scarsini (2004)](https://doi.org/10.1016/S0378-3758(03)00201-5), Example 1, also give a symmetric ternary counterexample with diagonal masses $2/9,3/9,2/9$ and masses $1/9$ at the two off-diagonal extremes, in addressing the unrestricted association versus weak-association question of Pemantle. Like the Esary–Proschan–Walkup example, this law is infinitely extendible: use the all-1 sequence with probability $1/3$, otherwise conditionally iid Bernoulli coordinates on $\{0,2\}$ with parameter $1/2\pm\sqrt{1/12}$, chosen with equal conditional probability. The resulting conditional diagonal probabilities are $1/3$ and off-diagonal probabilities $1/6$, as required. Their further independent-coordinate concatenations do not supply a nonextendible exchangeable sequence.

Shaked [Shaked (1979)](https://doi.org/10.1007/BF02480266), Example 2.2 (p. 71), studies a symmetric five-point law that is positively dependent by expansion but not positively dependent by mixture. Its normalized matrix has diagonal masses $4/42$ and off-diagonal cycle-edge masses $2/42,2/42,3/42,2/42,2/42$. It cannot be represented as a mixture of iid pairs, but it does admit an exchangeable extension to three. For every edge of mass $e$, put mass $3e/2$ on the uniformly permuted triple $(i,i,j)$ and the same mass on $(i,j,j)$. The desired ordered off-diagonal masses are $e$, and the contribution to each incident diagonal is $e/2$. These contributions at any vertex total at most $5/84<4/42$. Fill the remaining diagonal masses using constant triples; the resulting triple law has the prescribed pair marginal. This distinguishes failure of infinite extendibility from the stronger failure of one-step extension requested here.

Our contribution is precisely the preservation of weak association and nonassociation while preventing *every* longer exchangeable extension. It does not assert novelty for the ordinary separation of the two dependence notions, or a classification for all lengths.

## AI Usage
OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers
An independent OpenAI Dot researcher verified the mathematical proof, the exact original question and the related literature within the stated scope.

## References

- [Burton and Dabrowski (1992)](https://doi.org/10.4153/CJM-1992-045-1)
- [Esary, Proschan and Walkup (1967)](https://www.stat.cmu.edu/~brian/720/week02/esary-proschan-walkup-1967.pdf#page=7)
- [Hu, Müller and Scarsini (2004)](https://doi.org/10.1016/S0378-3758(03)00201-5)
- [Shaked (1979)](https://doi.org/10.1007/BF02480266)
