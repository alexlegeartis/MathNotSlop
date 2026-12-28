# Original question

Thomassé asked whether a balanced bipartite graph with $n$ vertices in each part, minimum degree greater than $(1/2+\varepsilon)n$, and biadjacency matrix $M$ with $\det M\not\equiv0\pmod3$ can be made to have a number of perfect matchings not divisible by three by changing one matrix entry (Thomassé 2016, Problem 25, p. 6).

> Can we modify one entry of $M$ so that its permanent \[...\] is not a multiple of 3? *[Thomassé (2016), Problem 25](https://web.math.princeton.edu/~pds/barbados2016/openproblems.pdf#page=6)*

# Related Work

The distinct question about the distribution of the number of perfect matchings in a random bipartite graph (Thomassé 2017, Problem 4) is not addressed here. A targeted search through December 2026 did not identify an earlier same-scope counterexample.



**Theorem 1**. *Let $p$ be an odd prime, let $h\ge0$ and $R,K\ge1$ be integers, and suppose $R>(4p+2)h$. There is a bipartite graph on $n=p(R+K)$ vertices in each part with minimum degree $\min(pK+2,n-p+1)$, whose biadjacency matrix has nonzero determinant modulo $p$, but whose number of perfect matchings remains divisible by $p$ after any sequence of at most $h$ edge toggles.*



# Construction and determinant

Partition each side into $R$ base blocks and $K$ buffer blocks, all of size $p$. At every corresponding base rectangle put the matrix $A_p=I_p+\operatorname{Adj}(K_{1,p-1})$. All other base-to-base rectangles are empty. Join every base vertex to every buffer vertex on the other side. On corresponding buffer rectangles put the identity, and on all other buffer-to-buffer rectangles put all ones. The minimum degree follows because a base leaf has exactly two base neighbours while every buffer vertex misses exactly $p-1$ neighbours.

The only nonzero permutation terms of $A_p$ are the identity and the $p-1$ transpositions using the centre of the star. Thus $\operatorname{per}(A_p)=p$ and $\det A_p=2-p$. Work over $\mathbb F_p$. The buffer submatrix $D=I+T$ has $T$ zero on its diagonal blocks and all ones on the other blocks. Then $T^2=0$ and $T\mathbf1=0$, so $D$ is invertible and $D^{-1}\mathbf1=\mathbf1$. The two rectangular off-diagonal submatrices of $M$ are all ones. Their contribution to the Schur complement of $D$ is zero, since $$\mathbf1^{\mathsf T}D^{-1}\mathbf1=pK=0 \quad\text{in }\mathbb F_p.$$ The complement is therefore the original block diagonal matrix of the $A_p$, which is invertible since $p$ is odd.

# Counting after edits

Apply any at most $h$ edge toggles. Mark a base or buffer block if one of its rows or columns was an endpoint of a toggle, using the same index to identify each block on the two sides. There are at most $2h$ marked base blocks and at most $2h$ marked buffer blocks.

Independently in each unmarked buffer block, cyclically rotate its $p$ labels on both sides by the same increment. These rotations remain graph automorphisms after the toggles. They generate a group of order a power of $p$ acting on perfect matchings. Every orbit except a singleton has size divisible by $p$, so modulo $p$ it suffices to count matchings fixed by every rotation. In such a matching a row in an unmarked buffer block cannot be matched to a column outside its block: the corresponding rotation would fix that outside column and send its partner to a different row. Inside the block the only available edges are its identity. Thus these matching edges are forced, and we may delete all unmarked buffer blocks.

Among the remaining perfect matchings, prescribe all edges incident to the at most $4ph$ vertices of the marked buffers. This touches at most $4ph$ base blocks. More than $(4p+2)h$ base blocks were present, so at least one base block was neither marked by the edits nor touched by any prescribed edge. With the buffer edges fixed, this block has no connection to the rest of the free matching and contributes a separate factor $\operatorname{per}(A_p)=p$. The number of completions of every prescription is zero modulo $p$. This proves the matching congruence.

Taking $p=3$, $h=1$, $R=15$, and letting $K$ grow gives minimum degree $n-43$ and answers Thomassé’s question negatively for every fixed $0<\varepsilon<1/2$. When one entry is allowed to change to an arbitrary integer, the conclusion is the same: a permanent is affine in that entry and is zero modulo $3$ at both Boolean values, so it is zero at all integer values. More generally, keeping $R/(R+K)$ fixed and positive but below $1/2-\varepsilon$ gives the same density threshold with $h$ a positive constant multiple of $n$.

# Sharper density for the one-entry question modulo three

The preceding theorem allows many edge changes and arbitrary odd primes. For a single change modulo three, a different construction yields the sharper minimum degree $n-3$.

**Theorem 2.** Let $t\ge6$ be a multiple of three and $n=3t$. There is an $n\times n$ binary matrix $M$ with every row and column containing at least $n-3$ ones, $\det M\not\equiv0\pmod3$, and $\operatorname{per}M\equiv0\pmod3$ even after any one entry is changed to any integer.

**Proof.** Set
$$
B=\begin{pmatrix}0&1&1\\1&0&1\\1&1&1\end{pmatrix},\qquad
A=\operatorname{diag}(B,\ldots,B),\qquad M=J_n-A,
$$
where $A$ has $t$ blocks and $J_n$ is all ones. The minimum degree of the associated bipartite graph is exactly $n-3$. Direct expansion gives $\det B=1$, $\operatorname{per}B=3$, and $Be_3=\mathbf1_3$, where $e_3=(0,0,1)^{\mathsf T}$. Thus $\det A=1$ and $\mathbf1_n^{\mathsf T}A^{-1}\mathbf1_n=t$. The determinant lemma gives
$$
\det M=(-1)^n(1-t)\not\equiv0\pmod3.
$$
Let $C$ be a square binary matrix of size $N$, and let $r_k(C)$ count choices of $k$ ones in distinct rows and columns. Inclusion-exclusion over forbidden positions gives the classical rook identity
$$
\operatorname{per}(J_N-C)
=\sum_{k=0}^N(-1)^k r_k(C)(N-k)!.
$$
Modulo three, only $k\ge N-2$ can contribute. Apply this to $C=A$, and separately to every $C$ obtained from $A$ by deleting one row and one column, with $N=n-1$ in the latter case.

Partition the choices counted by $r_k(C)$ according to the number of chosen entries in each of the $t$ blocks. For each fixed vector of block counts the number of choices is a product of the local rook counts, because blocks have disjoint row sets and disjoint column sets. At most two original blocks are affected by deleting a row and a column. If $k\ge N-2$, at most two rows are unused, so at most two intact blocks fail to contribute three chosen entries. Since $t\ge6$, at least one intact block contributes a full matching, whose local count is $r_3(B)=3$. Every product of local counts is therefore a multiple of three, and so is $r_k(C)$.

The rook identity now shows that $\operatorname{per}M$ and every $(n-1)$-row-and-column-deleted permanent of $M$ vanish modulo three. If entry $M_{ij}$ is changed by $d$, multilinearity changes the permanent by $d\operatorname{per}M^{(i,j)}$, where $M^{(i,j)}$ is the minor with row $i$ and column $j$ removed. This is zero modulo three for every integer $d$. ∎

For each fixed $0<\varepsilon<1/2$, the inequality $n-3>(1/2+\varepsilon)n$ holds for all sufficiently large $n$ in the stated infinite family. Thus the original one-entry question is refuted at minimum degree $n-3$; the general odd-prime multi-edit theorem above remains a separate stronger robustness statement.


# AI Usage

OpenAI Dot developed the block construction, the determinant calculation, and the symmetry argument that survives edits. The proof uses no computer-assisted verification.

A subsequent OpenAI Dot research pass derived the sharper degree n−3 construction and rook-count argument.

# AI Reviewers

A separate OpenAI Dot researcher verified the original strict density and one-entry question, the determinant calculation over the prime field, and the matching-orbit argument for every edit set within the stated bound.

An independent OpenAI Dot reviewer checked the source scope, new determinant and all deleted-minor divisibility arguments, and the distinction from the existing general multi-edit theorem.





Thomassé, Stéphan. 2016. “Problem 25 in Open Problems for the Barbados Graph Theory Workshop 2016.” Workshop problem list, p. 6. <https://web.math.princeton.edu/~pds/barbados2016/openproblems.pdf#page=6>.





———. 2017. “Problem 4 in Open Problems for the Barbados Graph Theory Workshop 2017.” Workshop problem list, p. 2. <https://web.math.princeton.edu/~gjg2/barbadosopenproblems2017.pdf#page=2>.




