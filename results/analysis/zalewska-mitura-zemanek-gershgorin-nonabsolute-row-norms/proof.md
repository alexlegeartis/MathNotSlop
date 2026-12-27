# Gerschgorin row norms need not dominate the one-norm (1997)

[Original source](https://pdfs.semanticscholar.org/90f1/aa89a967eb666c6beea2476841ac5fea5965.pdf#page=3). Complete answer to Question 1, printed p.429. Complex norms on off-diagonal row vectors in increasing column order; the dimension-three example is even permutation-invariant. No claim about the other unitary-intersection questions.

### Theorem
For each $n\ge3$ there exists a norm $\nu$ satisfying the eigenvalue inclusion in Question~1 for every complex $n$-by-$n$ matrix, but
$$
\nu(1,i,0,\ldots,0)\le \frac{39}{20}<2.
$$
For $n=3$ this norm is permutation-invariant. For $n=2$, and for absolute norms in all dimensions, the inclusion holds for every matrix if and only if $\nu\ge\|\cdot\|_1$.

### Dual characterization
All row deletions and vector deletions use the same increasing order of the remaining indices. Use the bilinear pairing $v\cdot y=\sum_j v_j y_j$; let $q$ denote the dual of $\nu$ for this pairing. We claim the required inclusion is equivalent to there being no $x\ne0$ such that
\begin{equation}\label{strict}
 |x_i|<q(x_{-i})\qquad (1\le i\le n).
\end{equation}
Indeed, if an eigenvalue $\lambda$ of $A$ lies outside all the proposed discs, its eigenvector $x$ satisfies
$$
 |\lambda-a_{ii}|>\nu(v_i),\qquad
 (\lambda-a_{ii})x_i=v_i\cdot x_{-i},
$$
where $v_i=(a_{ij})_{j\ne i}$. For $x_i\ne0$ the row functional is nonzero and the dual norm inequality gives~\eqref{strict}. For $x_i=0$ the deleted vector is nonzero and the same strict inequality holds. Conversely, from a vector satisfying~\eqref{strict}, construct a matrix with $Ax=0$: when $x_i\ne0$, choose $v_i$ with $\nu(v_i)=1$ attaining $|v_i\cdot x_{-i}|=q(x_{-i})$ and take $a_{ii}=-(v_i\cdot x_{-i})/x_i$. When $x_i=0$, take $v_i=0$ and $a_{ii}=1$. Every disc then excludes zero, proving the equivalence.

### The counterexample
Set $a=39/20$. For $n\ge3$ define the complex norm
$$
q(y)=\max\left\{\frac{|y_1+iy_2|}{a},
                    \frac{|y_1-iy_2|}{a},
                    \frac12\|y\|_\infty\right\},
\qquad
\nu(v)=\sup_{q(y)\le1}|v\cdot y|.
$$
The third seminorm in the maximum separates points, so $q$ is a norm; finite-dimensional duality shows it is precisely the dual of $\nu$. By definition $\nu(1,i,0,\ldots,0)\le a$, giving the claimed failure of domination. When $n=3$, interchanging the two coordinates interchanges the first two moduli up to unit factors and preserves the third; hence both $q$ and $\nu$ are permutation-invariant.

Suppose~\eqref{strict} holds for some $x\ne0$ and normalize $\|x\|_\infty=1$. Choose $k$ with $|x_k|=1$. The last branch of $q$ is at most $1/2$ on all the deletion vectors. If $k\le3$, the inequality at $k$ therefore forces the other two of $x_1,x_2,x_3$ to have moduli with sum greater than $a$. Both have modulus greater than $a-1=19/20$. If $k\ge4$, the same argument gives $|x_1|,|x_2|>a-1$. Then the inequality at $1$ yields
$$
 |x_2|+|x_3|>a|x_1|>a(a-1),
 \qquad |x_3|>a(a-1)-1=\frac{341}{400}.
$$
In either case $|x_1|,|x_2|,|x_3|>1/2$. Consequently the first three inequalities in~\eqref{strict} must come from the first two branches of $q$. There are signs $s_1,s_2,s_3\in\{-1,1\}$ with
$$
 |x_2+s_1ix_3|>a|x_1|,\quad
 |x_1+s_2ix_3|>a|x_2|,\quad
 |x_1+s_3ix_2|>a|x_3|.
$$
Let $x^{(3)}=(x_1,x_2,x_3)^T$ and
$$
 B=\begin{pmatrix}0&1&s_1i\\
 1&0&s_2i\\1&s_3i&0\end{pmatrix}.
$$
The diagonal entries of $B^*B$ are all $2$, and the three entries above the diagonal are purely imaginary, each of modulus $1$. Thus $B^*B-2I=iK$, where $K$ is real skew-symmetric, with all three off-diagonal entries above the diagonal of modulus $1$. The Hermitian matrix $iK$ has trace and determinant zero and trace of its square equal to $6$. Its eigenvalues are $0,\sqrt3,-\sqrt3$. It follows that
$$
 \|Bx^{(3)}\|_2^2\le(2+\sqrt3)\|x^{(3)}\|_2^2
       <a^2\|x^{(3)}\|_2^2.
$$
The three strict inequalities imply the opposite strict inequality. This contradiction proves the required inclusion for every matrix.

### Positive cases
For $n=2$ every complex norm is $\nu(z)=c|z|$. Applying the inclusion to the matrix with diagonal zero and both off-diagonal entries one gives $c\ge1$. For the absolute-norm case, suppose there is $v$ with $\nu(v)<\|v\|_1$. Put $w=(|v_j|)_j$; absolute invariance gives $\nu(w)=\nu(v)<\sum_j w_j$. Use $w$ in every off-diagonal row and put $a_{ii}=-\sum_j w_j$ for every $i$. The all-ones vector is in the kernel of this matrix, whose row discs all miss zero. This contradicts the inclusion. Conversely, a norm dominating the one-norm yields the inclusion by the classical Gerschgorin theorem. The empty-coordinate norm at $n=1$ is trivial.

### Related work and scope
The original question follows the discussion of sharpness of the ordinary row-sum discs in (see zmz). The counterexample does not restrict to monotone or absolute norms; the theorem explains why a proof of necessity under that extra assumption would not settle Question~1. Chang, Gau, Wang and Wu (see chang) study the numerical range and symmetrized Gerschgorin discs, a different setting from the arbitrary fixed norm in Question~1. The same-year dissertation cited by the original paper could not be inspected in full. No claim about the other questions of (see zmz) is made.

## AI Usage

An OpenAI research agent derived the dual-norm criterion, the three-coordinate counterexample and the positive-case proof, and inspected the original question and related literature.

## AI Reviewers

An independent OpenAI mathematical reviewer checked the rendered primary Question 1, the duality and eigenvalue criterion, the complex norm, the sign-independent matrix calculation, and the dimensional scope. No formal verification is claimed.
