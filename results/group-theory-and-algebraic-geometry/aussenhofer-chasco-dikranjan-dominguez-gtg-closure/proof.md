# The closure of a group-topology-generating neighborhood need not be GTG (2009)

We give a negative answer to Question 6.1 of Außenhofer, Chasco, Dikranjan and Domínguez (2009). A symmetric neighborhood in the additive group of the Euclidean plane generates its usual topology through the GTG construction, but the closure of this neighborhood is not GTG. The construction uses the density of odd-over-odd rationals and their disjointness from their doubles.

## The question

For an abelian group $G$ and a symmetric subset $U$ containing zero, write
$$
(1/n)U=\{x\in G:jx\in U\text{ for every }1\le j\le n\}.
$$
Following Außenhofer, Chasco, Dikranjan and Domínguez ([Außenhofer et al. (2010)](https://doi.org/10.1016/j.jmaa.2010.04.026), Definition 4.2), the set $U$ is called group-topology-generating (GTG) if the family $\{(1/n)U:n\ge1\}$ is a neighborhood basis at zero for a group topology $\mathcal T_U$ on $G$, not necessarily Hausdorff. Their Proposition 4.4 states that $U$ is GTG if and only if there is an integer $m\ge1$ such that
$$
(1/m)U+(1/m)U\subseteq U.
$$
In the December 2009 preprint, the authors pose Question 6.1 ([Außenhofer et al. (2009)](https://arxiv.org/abs/0912.2946v1), p. 27):
> Is the closure of every GTG set in a topological group again a GTG set?

**Theorem.**
There is a GTG neighborhood $U$ of zero in the additive group $\mathbb R^2$ for which $\mathcal T_U$ is the Euclidean topology, but whose closure is not GTG.


**Proof.**
Write $B_r=\{z\in\mathbb R^2:\|z\|_2\le r\}$, let $e_1,e_2$ be the standard coordinate vectors, and put
$$
D=\{p/q:p,q\text{ odd integers},\ q>0,\ |p/q|>1\}.
$$
The desired neighborhood is
$$
U=B_1\cup De_1\cup De_2.
$$
It is symmetric and contains $B_1$.

The set of odd-over-odd rationals is dense in $\mathbb R$: for each real $t$ and positive odd $q$, an odd integer $p$ can be chosen with $|p-qt|\le1$. As $q$ tends to infinity through odd integers, $p/q$ tends to $t$. Hence $D$ is dense in the two open intervals where $|t|>1$. Moreover $D\cap 2D=\varnothing$: an equality $2p/q=p'/q'$ would equate the even integer $2pq'$ to the odd integer $p'q$.

For every positive integer $k$ we claim
$$
 B_{1/(2k)}\subseteq (1/(2k))U\subseteq B_{1/k}.
$$
The first inclusion holds since $jx\in B_1$ whenever $\|x\|_2\le1/(2k)$ and $1\le j\le2k$. For the second, suppose $x\in(1/(2k))U$ and $\|x\|_2>1/k$. Then $kx$ and $2kx$ both belong to $U$ and both lie outside $B_1$. They must therefore lie on the same coordinate axis, with coefficients in $D$, one twice the other. This contradicts $D\cap2D=\varnothing$.

Taking $k=2$, we have
$$
(1/4)U+(1/4)U\subseteq B_{1/2}+B_{1/2}=B_1\subseteq U.
$$
Proposition 4.4 gives the GTG property. The two inclusions for all $k$ also show that the neighborhoods $(1/n)U$ form a basis for the usual Euclidean topology: each contains a Euclidean ball, and every Euclidean ball contains one of the sets $(1/(2k))U$.

By the density of $D$ on each tail, the closure of $U$ is exactly
$$
V=B_1\cup \mathbb R e_1\cup\mathbb R e_2.
$$
Indeed, both axes are contained in the closure, and the set on the right is closed. For every integer $m\ge1$, the points $2e_1$ and $2e_2$ lie in $(1/m)V$, as all their positive integer multiples are on the axes. Their sum $(2,2)$ belongs to neither axis and has norm $\sqrt8>1$. Thus
$$
(1/m)V+(1/m)V\not\subseteq V
\qquad (m\ge1).
$$
The GTG criterion fails for every $m$.


## Related results and scope

The two coordinate axes already appear as non-pseudoconvex and non-GTG sets in Examples 4.1 and 4.6 of ([Außenhofer et al. (2009)](https://arxiv.org/abs/0912.2946v1)); Proposition 4.5 identifies pseudoconvexity with the GTG property for symmetric star-shaped subsets of a vector space. Example 4.10(b) concerns an intersection of GTG sets which is not GTG, whereas Theorem 4.17 establishes that certain specially constructed GTG sets have compact GTG closures. The additional ingredient here is the dense, arithmetically separated set on the two axes, which yields a GTG neighborhood in the Euclidean topology before taking its closure.

The authors' sequel ([Außenhofer et al. (2011)](https://doi.org/10.1016/j.jmaa.2011.03.056)) and the survey of Dikranjan and Megrelishvili ([Dikranjan–Megrelishvili (2014)](https://doi.org/10.2991/978-94-6239-024-9_6), Definition 7.29) study the wider theory of locally GTG groups. Our counterexample concerns Question 6.1 alone. No conclusion about Question 6.2 or the other questions in Section 6 is asserted. The exact question is in the directly accessible 2009 preprint; the publisher's final full text was not accessible for comparison. No absolute priority claim is made.

## AI Usage
OpenAI Dot developed the counterexample and its proof.

## AI Reviewers
A separate OpenAI Dot researcher independently verified the proof, exact source question, and scoped prior work. No human peer review or proof-assistant verification is claimed.
