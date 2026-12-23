#### Original question.

The level poset of a binary matrix $M$ has elements $(i,t)$, with $i\in\{1,\ldots,n\}$ and $t\in\mathbb Z$. Its cover relations are $(i,t)\prec(j,t+1)$ when $M_{ij}=1$. The original paper concludes with the question:

> “An open question is if the eigenvalues or other classical matrix invariants carry information about the corresponding level poset, such as if the poset is Eulerian or shellable.” *Ehrenborg, Hetyei and Readdy (Ehrenborg, Hetyei, and Readdy 2013, sec. 9, p. 24) (2010 preprint)*

We answer the determination question in the negative. We use *shellable* here to mean that every finite interval has a shellable order complex of its proper part, as in the examples in (Ehrenborg, Hetyei, and Readdy 2013). This does not imply that every spectral restriction is uninformative.



**Theorem 1**. *There are primitive $4\times4$ binary matrices $A,B$ similar over $\mathbb R$ such that the level poset of $A$ is Eulerian and every finite interval is shellable, whereas the level poset of $B$ has neither property.*





*Proof.* Take $$A=\begin{pmatrix}1&1&1&0\\1&0&1&1\\0&1&0&1\\1&0&1&1\end{pmatrix},
 \qquad
 B=\begin{pmatrix}1&1&1&1\\1&0&1&1\\0&0&1&1\\1&1&0&0\end{pmatrix}.$$ Matrix $A$ is precisely the underlying matrix of Examples 4.7 and 6.10 of (Ehrenborg, Hetyei, and Readdy 2013); those examples prove its Eulerian and interval-shellable properties, respectively. All entries of $A^3$ and $B^2$ are positive. Direct calculation gives $$\det(\lambda I-A)=\det(\lambda I-B)=\lambda^2(\lambda^2-2\lambda-2).$$ For example, the traces of the first four powers in both cases are $2,8,20,56$, which give the displayed polynomial by Newton’s identities. Both ranks are three: rows 2 and 4 of $A$ coincide, with rows 1–3 independent, while row 1 of $B$ is the sum of rows 3 and 4, with rows 2–4 independent. Thus the zero eigenvalue has one Jordan block of order two for both matrices, and $1\pm\sqrt3$ are simple. They are similar over $\mathbb R$.

On the other hand, $$B^2=\begin{pmatrix}3&2&3&3\\2&2&2&2\\1&1&1&1\\2&1&2&2\end{pmatrix}.$$ The interval from $(3,0)$ to $(1,2)$ has exactly one rank-one element (since $(B^2)_{31}=1$). The alternating sum of its rank sizes is $1-1+1=1$, so it is not Eulerian.

In the interval from $(3,0)$ to $(1,3)$, the proper elements have labels $3,4$ at rank 1 and $1,2,4$ at rank 2. Indeed these are respectively the out-neighbors of 3 and the in-neighbors of 1, all of which are admissible because $B^2$ is positive. Comparabilities between the two ranks are exactly $$(3,1)<(4,2),\qquad (4,1)<(1,2),\qquad (4,1)<(2,2).$$ Its order complex is the disjoint union of an edge and a two-edge path. A shellable pure one-dimensional complex with more than one edge must be connected: every edge after the first in a shelling meets the union of preceding edges in a nonempty vertex set. Hence this interval is not shellable. ◻



#### Scope and related work.

The original paper supplies finite matrix tests for the Eulerian property and a vertex-shelling criterion; these use Boolean powers of the matrix instead of similarity invariants. Ehrenborg (Ehrenborg 2024) gives further examples of level Eulerian posets with explicit $cd$-index series. The conclusion here is limited to spectral or ordinary similarity determination, even among primitive matrices, not to all invariants of the underlying labeled binary matrix. The affirmative example is taken from the original paper; the new part is the similar negative example and the two exact interval obstructions.

# AI Usage

OpenAI Dot derived the four-dimensional counterexample by a finite matrix search followed by exact calculations, examined the original examples, and wrote the proof.

# AI Reviewers

A separate OpenAI research agent independently checked the characteristic polynomials, ranks, primitivity, both interval obstructions, and original source. No human or proof-assistant verification is claimed.





Ehrenborg, Richard. 2024. “Two Classes of Level Eulerian Posets.” *Discrete Mathematics* 347. <https://arxiv.org/abs/2406.10080>.





Ehrenborg, Richard, Gábor Hetyei, and Margaret Readdy. 2013. “Level Eulerian Posets.” *Graphs and Combinatorics*. <https://arxiv.org/abs/1009.3585>.




