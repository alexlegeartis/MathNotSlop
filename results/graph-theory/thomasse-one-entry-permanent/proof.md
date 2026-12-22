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

# AI Usage

OpenAI Dot developed the block construction, the determinant calculation, and the symmetry argument that survives edits. The proof uses no computer-assisted verification.

# AI Reviewers

A separate OpenAI Dot researcher verified the original strict density and one-entry question, the determinant calculation over the prime field, and the matching-orbit argument for every edit set within the stated bound.





Thomassé, Stéphan. 2016. “Problem 25 in Open Problems for the Barbados Graph Theory Workshop 2016.” Workshop problem list, p. 6. <https://web.math.princeton.edu/~pds/barbados2016/openproblems.pdf#page=6>.





———. 2017. “Problem 4 in Open Problems for the Barbados Graph Theory Workshop 2017.” Workshop problem list, p. 2. <https://web.math.princeton.edu/~gjg2/barbadosopenproblems2017.pdf#page=2>.




