# A prefactor-equivalence obstruction to real-rooted graph polynomials (2013)

Alexey Kravatskiy

Research led by OpenAI Dot

A graph polynomial of constant degree two with nonnegative integer coefficients need not have a real-rooted representative in its prefactor equivalence class. Three similar trees yield a homogeneous polynomial relation that is preserved by common prefactors and substitutions. A sum-of-squares argument then rules out such a representative, answering both clauses of a question of Makowsky, Ravve and Blanchard.

## The question

Makowsky, Ravve and Blanchard asked in [arXiv:1309.1941v1, p. 18, Remark 4.29](https://arxiv.org/pdf/1309.1941v1#page=18) (Remark 4.28 in [version 3, p. 18](https://arxiv.org/pdf/1309.1941v3#page=18), and Remark 4.29, p. 17 of the [journal version](https://doi.org/10.1016/j.ejc.2014.03.003)):

> Can we replace d.p.-equivalence by prefactor equivalence in Theorem 4.18 and Corollary 4.28?

The cited results give, for every real-coefficient graph polynomial
$$
P(G;X)=\sum_{i=0}^{s(G)}h_i(G)X^i,
$$
where $s(G)$ is a similarity function, a distinctively equivalent graph polynomial with only real roots. The corollary also bounds the absolute values of the roots by 2. The question asks whether the stronger equivalence relation can be used in both results.

Two finite graphs are *similar* if their numbers of vertices, edges and connected components agree. A similarity function takes the same value on similar graphs. By Definition 3.2 of the original paper, two univariate graph polynomials $P,Q$ are *prefactor equivalent* if each is obtained from the other by a similarity prefactor and a similarity substitution. Thus there are similarity functions $a,b,c,d$ such that
$$
Q(G;X)=a(G;X)P(G;b(G;X)),\qquad
P(G;X)=c(G;X)Q(G;d(G;X)).
$$
The graph polynomials are isomorphism-invariant, but may have different values on similar nonisomorphic graphs.

## The obstruction

**Theorem.** There is a graph polynomial $P(G;X)$ of constant degree two with nonnegative integer coefficients bounded by 2 for which no prefactor-equivalent real-coefficient graph polynomial has only real roots on every graph. This holds even without a degree restriction on the proposed representative.

**Proof.** Take three trees on five vertices: $T_0=P_5$, the tree $T_1$ with edges $12,13,14,45$, and $T_2=K_{1,4}$. They are nonisomorphic by their different maximum degrees, and all have similarity parameters $(5,4,1)$. Define
$$
P(G;X)=
\begin{cases}
X(X+1),&G\cong T_1,\\
X^2+(X+1)^2,&G\cong T_2,\\
(X+1)^2,&\text{otherwise}.
\end{cases}
$$
This is an isomorphism invariant on all finite graphs with $s(G)=2$. Write $P_i(X)=P(T_i;X)$. The key homogeneous identity is
$$
P_0P_2=P_1^2+P_0^2. \tag{1}
$$
Moreover, $P_1$ is not proportional to $P_0$.

Suppose that $Q$ is the asserted real-rooted representative and write $Q_i(X)=Q(T_i;X)$. Since the trees are similar, both directions of the equivalence on these graphs use common functions:
$$
Q_i(X)=a(X)P_i(b(X)),\qquad
P_i(X)=c(X)Q_i(d(X)),\quad i=0,1,2.
$$
Every $Q_i$ is nonzero, by the reverse identity. Substituting $b$ into (1) and multiplying by $a^2$ gives the polynomial identity
$$
Q_0Q_2=Q_1^2+Q_0^2. \tag{2}
$$
If the similarity functions have singularities, the identity holds wherever the representations are defined, and hence as a polynomial identity.

Let $D$ be a greatest common divisor of $Q_0,Q_1$ in $\mathbb R[X]$, and set $Q_0=DA,\ Q_1=DB$, where $A,B$ are coprime. Equation (2) becomes
$$
D^2(A^2+B^2)=Q_0Q_2.
$$
The polynomial $A^2+B^2$ divides a product of nonzero real-rooted polynomials and therefore has only real roots. But it has no real root: such a root would be common to $A$ and $B$. Hence $A^2+B^2$ is constant. The leading terms of the two squares cannot cancel, so $A$ and $B$ are constants.

Consequently $Q_1=\lambda Q_0$ for some real constant $\lambda$. The reverse equivalence implies $P_1=\lambda P_0$, contradicting their explicit values. Thus no such $Q$ exists. In particular there is no prefactor-equivalent representative with all roots real and of absolute value at most 2. $\square$

## Related work

The original paper's introduction, Section 1.6, already indicates the need for d.p.-equivalence in the real-and-bounded-root assertion, and [Makowsky's lecture of 24 December 2014, slide 44](https://janos.cs.technion.ac.il/COURSES/Vienna-2014/technion-roots.pdf#page=44), repeats this point. The latter presentation's proof on slide 49 concerns bounds on complex roots, rather than a class-level impossibility theorem. The explicit question remains the strengthened existence statement in Remark 4.29. The construction above supplies an obstruction to an entire prefactor equivalence class, rather than merely showing that two d.p.-equivalent polynomials are not prefactor equivalent, as illustrated in Example 3.6 of the original paper.

[Kotek, Makowsky and Ravve (2018)](https://doi.org/10.1016/j.ejc.2017.08.002) discuss the dependence of root locations on substitutions and prefactors. [Makowsky and Ravve (2016)](https://doi.org/10.1007/978-3-662-52921-8_18), and the expanded [Makowsky, Ravve and Kotek (2019)](https://doi.org/10.1016/j.apal.2019.04.007), study semantic equivalence and multivariate stability; the latter also reproduces the original prefactor-equivalent complex-root density theorem. [Farr and Morgan (2024)](https://arxiv.org/abs/2406.15746) and [Makowsky's survey (2024)](https://arxiv.org/abs/2405.02617v2) further discuss distinguishing power and graph-polynomial roots. These results concern different equivalence or root-location assertions. Our obstruction does not alter the original affirmative d.p.-equivalence results.

## AI Usage

OpenAI Dot developed the proof and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, mathematical proof and related literature.

[PDF](note.pdf) · [Bibliography](refs.bib)
