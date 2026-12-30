# Sharp absolute inverse-LU bounds for tridiagonal matrices (1990)

For every nonsingular real row-diagonally dominant tridiagonal matrix, the product of the entrywise absolute inverse LU factors is at most three times the absolute inverse, entrywise. The factor three is sharp. The 1990 tridiagonal conjecture of Higham was answered by Huang, Liu, and Zhu in 2014. This note gives a self-contained derivation of the sharp entrywise factor three, using a signed first-return expansion and a chain factorization.

<div class="theorem">

Let $A\in\mathbb R^{n\times n}$ be nonsingular, real, tridiagonal, and weakly diagonally dominant by rows. For its no-pivot factorization $A=LU$, entrywise, $$|A^{-1}|\le |U^{-1}||L^{-1}|\le3|A^{-1}|.$$ For $n\ge2$ the constant is best possible, including as a supremum within strictly dominant matrices.

</div>

# A walk expansion

Every diagonal entry is nonzero. Scaling the rows by the inverse diagonal reduces to $A=I-P$, where $P$ has zero diagonal and $\sum_j|P_{ij}|\le1$; the desired comparison is unchanged by the row scaling. Normalize $L$ to unit diagonal, without changing the product of the absolute inverse factors. Assume first $\|P\|_\infty<1$. Every leading block $A_k$ is invertible, and its triangular factors and their inverses agree with the corresponding leading blocks of the full factors. Write $G_k$ for $A_k^{-1}$ padded by zeros, $G_0=0$. Then $$G_k-G_{k-1}=(U^{-1}e_k)(e_k^TL^{-1}),\qquad
(|U^{-1}||L^{-1}|)_{ij}=\sum_k|(G_k-G_{k-1})_{ij}|.$$ Fix a vertex $h$ and set $g_k=(A_k^{-1})_{hh}$ for $k\ge h$. The Neumann series sums signed walks from $h$ to itself confined to the first $k$ vertices. Write $r_k$ for the signed weight of nonempty first-return walks confined there, and set $r_{h-1}=0$. Absolute walk weights are substochastic transition probabilities; disjoint first-return walks have total absolute weight at most $\|P\|_\infty<1$. Partitioning by the maximum vertex shows $$\sum_{k=h}^n|r_k-r_{k-1}|<1,\qquad
g_k=(1-r_k)^{-1}>0 \quad(k\ge h).$$ The latter follows by concatenating first-return walks. Let $p,q$ be total positive and absolute negative variation of $r_k$, respectively, $d=1-p>q$, and $Q_k$ the cumulative negative variation. Thus $r_k\le p-Q_k$ and $g_n=(d+q)^{-1}$. At a negative step after $h$, with decrement $\delta>0$, $$g_{k-1}-g_k
\le \frac{\delta}{(d+Q_{k-1})(d+Q_k)}
=\frac1{d+Q_{k-1}}-\frac1{d+Q_k}.$$ Summing yields total negative variation at most $1/d-1/(d+q)\le g_n$. The initial step from $g_{h-1}=0$ to $g_h>0$ is positive. Consequently the total variation starting from zero is at most $3g_n$, proving the diagonal comparison for all strictly row-dominant matrices.

# The tridiagonal case

Here $L,U$ are bidiagonal. Their inverse entries factor along the chain: for $h=\max(i,j)$ and $k\ge h$, $$(U^{-1})_{ik}=a_{ih}(U^{-1})_{hk},\qquad
(L^{-1})_{kj}=(L^{-1})_{kh}b_{hj},$$ where $a_{ih}=\prod_{s=i}^{h-1}(-U_{s,s+1}/U_{ss})$ and $b_{hj}=\prod_{s=j}^{h-1}(-L_{s+1,s})$. Empty products are one, and zero off-diagonal entries cause no difficulty. Terms with $k<h$ vanish. The diagonal comparison multiplied by $|a_{ih}b_{hj}|$ proves the desired upper bound; the lower bound is the triangle inequality.

For weak dominance, every leading block is still nonsingular. Otherwise a nonzero null vector for $I-P_{[k]}$ has a nonempty set $I$ of maximum-modulus entries. Equality in the row absolute-sum bound forces all nonzero entries of each full row indexed by $I$ to be supported on $I$. The principal block $I-P_{II}$ is singular, and the zero block from $I$ to its complement implies singularity of the full matrix. Contradiction. Thus the triangular factors vary continuously under the strict perturbation $I-(1-\varepsilon)P$, and the inequality passes to the limit.

# Sharpness

For $A=\left(\begin{smallmatrix}1&1\\-1&1\end{smallmatrix}\right)$, the lower and upper factors are $$L=\begin{pmatrix}1&0\\-1&1\end{pmatrix},
\quad U=\begin{pmatrix}1&1\\0&2\end{pmatrix}.$$ The first columns of $|A^{-1}|$ and $|U^{-1}||L^{-1}|$ are $(1/2,1/2)^T$ and $(3/2,1/2)^T$. Thus the ratio for $y=e_1$ of infinity norms is three. Append identity blocks for every larger dimension. Strictly dominant perturbations approach the same ratio, as do strictly positive vectors approaching $e_1$. Dimension one has ratio one.

# Related work and scope

[Higham (1990, p. 527)](https://doi.org/10.1137/0611036) proved the factor $2n-1$, exhibited a limiting ratio of three in dimension two, and conjectured a dimension-independent bound. [Huang, Liu, and Zhu (2014)](https://doi.org/10.1007/s10543-014-0481-5) subsequently answered this conjecture; their published abstract and Drahoslava Janovská’s contemporaneous [zbMATH review Zbl 1310.65032](https://zbmath.org/6363084) identify this earlier solution for nonsingular real row-diagonally dominant tridiagonal matrices. Positive diagonal entries may be assumed by row scaling, as in the proof above. The full 2014 article was not available for direct comparison, so we make no claim of novelty of the sharp entrywise constant or the proof method. The present argument records a self-contained derivation of that bound. The broader question for dense matrices in [Higham (2002), Problem 15.8](https://doi.org/10.1137/1.9780898718027), is not addressed here.

## AI Usage

OpenAI Dot derived the signed first-return variation bound and the tridiagonal chain reduction, verified the sharp example, and drafted the proof.

## AI Reviewers

Independent OpenAI Dot review checked the original conjecture and the walk expansion, first-return variation, weak dominance limiting argument, and exact sharpness.

[Complete PDF](note.pdf) · [TeX source](note.tex) · [References](refs.bib).
