::: slopquestion
The product of two commuting ZMO-matrices is not a ZME-matrix. For commuting ZME-matrices $A,B$: Do $A$ and $B$ have a common complete set of projectors which is inflation-generated?
:::

#### Notation.

A real square matrix is a Z-matrix if its offdiagonals are nonpositive. ZM means that every positive integer power is Z; ZMA means, in addition, every such power is irreducible; ZMO means the odd powers are irreducible and the even powers are completely reducible but reducible (permutation block diagonal with irreducible diagonal blocks). ZME is the union of ZMA and ZMO.

We use two classical facts from [@friedlandhershkowitzschneider1987], restated as Theorems 2.6.1 and 2.6.3 in [@schneiderstuart1988]. A ZME-matrix of order $n\ge2$ is diagonalizable with real distinct eigenvalues $\lambda_1<\lambda_2<\cdots$ (each possibly repeated except for the simple minimum $\lambda_1$), and $|\lambda_1|\le\lambda_2$. It is ZMO precisely when $\lambda_1=-\lambda_2$ and ZMA precisely when $\lambda_1>-\lambda_2$. Its spectral projectors form an inflation-generated complete set. Commuting diagonalizable real matrices with real spectra admit a simultaneous real eigenbasis, by restricting one to the eigenspaces of the other.

#### Conjecture 8.4 holds.

Let $A,B$ be commuting ZMO-matrices with minimum eigenvalues $-a,-b$, respectively, where $a,b>0$. All their remaining eigenvalues are at least $a,b$, respectively. By Perron--Frobenius applied to a suitable scalar shift $tI-A$, the minimum eigenvalue of $A$ has a strictly positive eigenvector $v$. Because its eigenspace is one-dimensional and $A,B$ commute, $Bv$ belongs to that eigenspace. Since $v>0$ and $B$ is an irreducible Z-matrix, Perron--Frobenius also gives $Bv=-bv$. Thus the simultaneous eigenbasis has just one joint negative-negative direction, and every other joint eigenvalue pair is positive-positive. In particular $AB$ has strictly positive spectrum.

We use the following elementary support observation (cf. [@friedlandhershkowitzschneider1987], Lemma 2.5). If $C,C^2$ are Z, $C_{ij}=0$ for $i\ne j$, and $C_{ik}<0,C_{kj}<0$ for a third index $k$, then $$(C^2)_{ij}=\sum_{h\ne i,j}C_{ih}C_{hj}>0,$$ a contradiction. Induction along a simple directed path shows that every offdiagonal entry in an irreducible diagonal block of such a completely reducible $C$ is strictly negative.

Apply this to $C=A^2$ and $D=B^2$. Their completely reducible diagonal blocks give two proper equivalence relations $P,Q$ on the index set, with $C_{ij}<0$ exactly when $i\ne j$ and $iPj$, and similarly for $D,Q$. If $P\cup Q$ is not transitive, by reversing endpoints when necessary choose distinct $i,k,j$ such that $iPk$, $kQj$, but $i,j$ are related in neither partition. Then $$[(AB)^2]_{ij}=(CD)_{ij}=\sum_{h\ne i,j} C_{ih}D_{hj}>0,$$ since all summands are nonnegative and the $h=k$ term is positive. Thus $AB$ is not ZM.

Otherwise $P\cup Q$ is an equivalence relation. It is not universal: if it were, choose $i,j$ not $P$-related, so they are $Q$-related. Because $Q$ is proper, an index $k$ outside their $Q$-class would be $P$-related to both $i$ and $j$, a contradiction. Both $C,D$ are block diagonal on the classes of $P\cup Q$, so the square $(AB)^2$ is reducible. But a ZME-matrix with positive spectrum must be ZMA, hence have an irreducible square. This contradiction proves the conjecture.

#### Question 8.7: a counterexample in order four.

Let $H$ be the orthogonal Walsh matrix, with rows and columns indexed by $\mathbb F_2^2$ and entries $H_{x\xi}=(-1)^{x\cdot\xi}/2$. Order the characters as $00,10,01,11$ and set $$A=H\operatorname{diag}(1,2,4,4)H^\mathsf T,\qquad
 B=H\operatorname{diag}(1,4,2,4)H^\mathsf T.$$ These commute and are positive definite. For every integer $m\ge1$, the offdiagonal entries of either $A^m$ or $B^m$ are $$\frac{1-2^m}{4}\quad\text{or}\quad\frac{1+2^m-2\cdot4^m}{4},$$ both strictly negative. Consequently each matrix is ZMA. Yet $$AB=H\operatorname{diag}(1,8,8,16)H^\mathsf T,
 \qquad (AB)_{00,11}=(1-8-8+16)/4=1/4>0.$$ If a common inflation-generated complete set existed, Theorem 8.5 of [@schneiderstuart1988] would imply that $AB$ is ZMA. It is not even Z, proving the negative answer. Alternatively, the four distinct joint eigenvalue pairs force the common decomposition to consist of the four Walsh rank-one projectors. All four have no zero entry, whereas Theorem 3.7 allows only two such projectors in a complete inflation-generated set.

#### The dimension threshold is sharp.

For order two, the spectrum of each ZME-matrix is simple. In order three, if either factor has simple spectrum, its spectral projector decomposition works jointly, since the one-dimensional eigenspaces are invariant under the other factor. If neither has simple spectrum, both have exactly two distinct eigenvalues, with the smaller simple and the other double. By the same positive-ray argument as above, they share their minimum eigenline. Their projections onto it also agree: they are commuting polynomial spectral projections with identical ranges, so their two products are respectively the two projections and thus equal. The common spectral set consisting of this projection and its complement is inflation-generated. Hence Question 8.7 is affirmative in dimensions two and three.

For any $n\ge4$, partition the $n$ indices into four nonempty blocks. Let $U\in\mathbb R^{n\times4}$ have normalized block indicator columns, with $U^\mathsf TU=I$ and $P=UU^\mathsf T$. Define $$A_n=UAU^\mathsf T+5(I-P),\qquad B_n=UBU^\mathsf T+5(I-P).$$ They commute, and $A_n^m=UA^mU^\mathsf T+5^m(I-P)$ for every positive $m$, likewise for $B_n$. Offdiagonal entries across distinct blocks are positive multiples of the corresponding negative offdiagonals of $A^m$ or $B^m$. Inside a block $b$ of size $s_b$, the offdiagonal is $((A^m)_{bb}-5^m)/s_b<0$, since $\|A^m\|_2=4^m$; the argument for $B$ is identical. Thus both matrices are ZMA. But $A_nB_n=UABU^\mathsf T+25(I-P)$ retains the positive entry between opposite-bit blocks, again refuting existence of a common inflation-generated set.

#### Relation to the source and subsequent work.

The original paper already proves the restricted product statement with a common inflation-generated decomposition (Theorem 8.2 and Corollary 8.3), and notes on p. 115 that overlap of the two second-eigenvalue spaces obstructs a ZME product. The block-support argument above handles all multiplicities without assuming a common such decomposition. The negative example uses the original Theorem 8.5, or independently Theorem 3.7. The underlying spectral decomposition and sign-graph observation go back to [@friedlandhershkowitzschneider1987]. Stuart's later papers on eigenvector tests and partial order graphs [@stuart1989; @stuart1990] were identified; their available descriptions concern individual matrices and the corresponding inflation sequences. We did not obtain the full 1990 paper or the 1986 thesis. Targeted searches and current problem catalogues did not reveal an earlier exact answer to either original question. This is not a claim of exhaustive priority.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent found the block-support proof and the Walsh counterexample, including the sharp dimension threshold, after reading the primary source. The argument uses exact finite-dimensional algebra and the cited spectral decomposition theorem, not computational evidence. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI Dot review checked the source-specific spectral facts, common negative line, square support partitions, the transitivity obstruction, the Walsh product and the embedding into all higher dimensions. The mathematical review passed. No Lean formalization is claimed.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
