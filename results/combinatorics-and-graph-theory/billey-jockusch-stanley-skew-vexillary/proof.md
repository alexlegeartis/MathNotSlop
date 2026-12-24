# Proof

## The questions

 Billey, Jockusch and
Stanley [@bjs p. 365, after Proposition 2.3; p. 366, after Corollary
2.4] define a permutation to be skew vexillary if its Schubert
polynomial is a flagged skew Schur polynomial. Strong skew vexillarity
means that one shape and flag work for all shifted permutations
$1_N\times w$, with flags increased by $N$. They ask whether skew
vexillarity implies the strong version, and whether their sufficient
condition (obtaining a skew shape from the Rothe diagram by arbitrary
column permutations and certain contained-row exchanges) is also
necessary. Both questions are also listed in Section 4.

::: theorem
**Theorem 1**. *The permutation $w=426135$ is skew vexillary but not
strongly skew vexillary. Its diagram cannot be converted into a skew
shape even by arbitrary row and column permutations.*
:::

## Schubert polynomial and Stanley limit


Write $X=x_1$, $Y=x_2$ and $Z=x_3$. The Lascoux--Schutzenberger
transition [@mac Section 4.16] uses the last descent $r$ of $w$, the
last $s>r$ with $w(s)<w(r)$, and $v=wt_{rs}$:
$$\mathcal S_w=x_r\mathcal S_v+
 \sum_{i<r:\,\ell(vt_{ir})=\ell(w)}\mathcal S_{vt_{ir}}.$$ For $426135$,
there are $r=3,s=6,v=425136$ and children $524136,452136$. For $425136$,
the descendant $423156$ and child $432156$ occur at $r=3,s=5$. For
$524136$, the corresponding descendant and child are $523146,532146$.
The next table lists the weakly decreasing Lehmer codes, giving monomial
Schubert polynomials.
$$\begin{array}{ccccc}423156&432156&523146&532146&452136\\(3,1,1)&(3,2,1)&(4,1,1)&(4,2,1)&(3,3,1)\end{array}$$
Substitution gives $$\mathcal S_{426135}=X^3YZ(XY+XZ+Y^2+YZ+Z^2).$$ This
is the flagged skew Schur polynomial
$$s_{(4,3,1,1,1)/(2,1,0,0,0)}(1,3,3,3,3).$$ Indeed the two top-row
entries must be $1,1$, and the last three single cells forming a column
must be $1,2,3$. The second row has two entries $a\le b$ with
$1\le a\le b\le3$ and $b\ge2$ by its overlap with the top row. The five
pairs give precisely the five monomials.

For $1_N\times w$, the first transition is shifted by $N$. No extra
child arises from an index $i\le N$: between $i$ and $N+3$ lies position
$N+1$ of value $N+4$, strictly between $i$ and $N+5$, so the
transposition increases length by at least three. The term multiplied by
$x_{N+3}$ vanishes in the coefficientwise stable limit. The two children
$524136,452136$ are 2143-avoiding and their Stanley symmetric functions
are straight Schur functions (see [@bjs p. 367]). Their sorted codes
give $$G_w=s_{(4,2,1)}+s_{(3,3,1)}.$$ -2.8ex -0.8ex -.2ex 1.45ex .2exNo
skew shape realizes this limit For any skew shape the lexicographically
largest exponent partition of a nonzero monomial of its skew Schur
function is the conjugate of its sorted column lengths. A column of
height $h$ has at most $\min(i,h)$ entries from $[i]$. Equality
simultaneously for each $i$ is attained by filling each column top to
bottom with $1,\dots,h$; the starting row of each column is weakly
decreasing left to right, giving weakly increasing rows. Thus the claim
follows by partial sums.

Apply it also to the transpose, using
$\omega(s_{\lambda/\mu})=s_{\lambda'/\mu'}$. The largest exponent
partitions of $G_w$ and $\omega G_w=s_{(3,2,1,1)}+s_{(3,2,2)}$ are
$(4,2,1)$ and $(3,2,2)$, respectively. Hence any skew shape with
function $G_w$ must have sorted column lengths $(3,2,1,1)$ and sorted
row lengths $(3,3,1)$.

Such a shape is impossible. It has four nonempty columns and three
nonempty rows; the two triple rows must overlap in two columns and the
single cell must lie in their overlap, since one column has height
three. Compress empty rows and columns, preserving weak decrease of both
row endpoints from top to bottom. The triple intervals must be $[2,4]$
above $[1,3]$. The singleton at column $j\in\{2,3\}$ cannot lie above
both (requiring $j\ge4$), below both ($j\le1$), or between them
(requiring $2\ge j\ge3$). Strong skew vexillarity would imply that $G_w$
is skew Schur, so it fails.

Finally the nonempty rows of the Rothe diagram of $426135$ have supports
$$\{1,2,3\},\quad\{1\},\quad\{1,3,5\}.$$ These give the same row and
column length multisets. No row or column permutations can make a skew
shape.

#### Scope.

The transition and flagged Schur machinery are classical; the explicit
permutation and row--column obstruction answer the two clauses. The
original paper's added-in-proof counterexamples address other
implications. We do not resolve the complete classification or necessity
in Proposition 2.4.

#### AI Usage.

OpenAI Dot found the permutation and produced the analytic proof.

#### AI Reviewers.

Independent mathematical and primary-source review checked the
transitions, flag and skew-shape obstruction.
