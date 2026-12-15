# Sharp Run Probabilities for Binary Two-Block Factors

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

Fix the marginal probability of one in a binary two-block factor of an independent identically distributed sequence. We determine the smallest probability of a run of ones of every length. The same process attains all the minima: strict comparisons of successive samples below marginal $1/2$, weak comparisons above it, and comparisons of continuous samples at equality. The two-site minimum is due to de Valk. Our proof compresses a finite relation and expresses its run generating function through the spectra of two totally nonnegative matrices.

## 1. The minimum for every length

Let $X_i=f(U_i,U_{i+1})\in\{0,1\}$, where the $U_i$ are independent with a common law and $f$ is measurable. Write $r_k=\Pr(X_1=\cdots=X_k=1)$, $r_0=1$, and $p=r_1$. We use

$$
H(z)=1+\sum_{k\ge0}r_k z^{k+1}.
$$

The order $\succeq$ on formal power series means coefficientwise inequality.

For $0<d\le1$ define a probability vector $w(d)$ by

$$
m=\lfloor 1/d\rfloor,\qquad
 a=\frac{m+\sqrt{m((m+1)d-1)}}{m(m+1)},\qquad
 w(d)=(\underbrace{a,\ldots,a}_{m},1-ma).
$$

Thus $\sum_i w_i^2=d$. We allow a final zero.

**Theorem 1.** Put $d=|1-2p|$. With $w=w(d)$ for $d>0$, the sharp bound is

$$
H(z)\succeq H_p(z):=
 \begin{cases}
   \prod_i (1+w_i z),&p<1/2,\\
   \exp z,&p=1/2,\\
   \prod_i (1-w_i z)^{-1},&p>1/2 .
 \end{cases}
$$

For each $p$ one process attains equality in every coefficient.

Indeed, take independent samples from the ordered alphabet with masses $w_i$. For $p<1/2$ use $X_i=\mathbf 1_{\{U_i<U_{i+1}\}}$. A run of $k$ ones requires $k+1$ strictly increasing samples, so its probability is the elementary symmetric polynomial of degree $k+1$ in $w$. For $p>1/2$ use $X_i=\mathbf 1_{\{U_i\le U_{i+1}\}}$ instead; the run probability is the complete homogeneous symmetric polynomial. At $p=1/2$ use continuous uniform samples, giving $r_k=1/(k+1)!$.

For $k=2$ this gives the minimum computed by de Valk [1]; see also Bondesson [2]. De Valk [3, §12, questions 3 and 4] asked for simpler and probabilistic approaches. Below we treat all lengths together. Section 5 gives another proof at length two by a reduction to the triangle density theorem. The argument uses the two-block representation, not just one-dependence.

**Proposition 2.** For any binary two-block factor and any $k\ge 1$,

$$
\Pr(X_1=\cdots=X_k)\ge\frac{2}{(k+1)!}.
$$

The bound is attained by comparing continuous independent samples.

*Proof.* This is the two-site window version of the persistence quantity studied for general finite windows by Alon and Feldheim [4, Theorem 2]. Apply Theorem 1 to both $X$ and its bit complement. For $p=1/2$ the conclusion is immediate. Otherwise put $s_j=\sum_i w_i^j$. The two target series sum to

$$
H_p(z)+H_{1-p}(z)=
 2\exp\left(z+\sum_{\substack{j\ge3\\j\text{ odd}}}s_j z^j/j\right)
 \cosh\left(\sum_{\substack{j\ge2\\j\text{ even}}}s_j z^j/j\right)
 \succeq 2\exp z .
$$

Take the coefficient of $z^{k+1}$. The two constant strings are disjoint events. □

## 2. Compressing a finite relation

It is enough to consider a uniform law on $N$ labels and a zero-one matrix $A$ for the relation. To see this, sample $V_1,\ldots,V_N$ independently from the original law and put $A_{ij}=f(V_i,V_j)$ for $i\ne j$, $A_{ii}=0$. The run probability for this matrix is the average of the products along all ordered $(k+1)$-tuples of indices, including repeats. The fraction with repeats is $O_k(1/N)$, and each of the other products has expectation $r_k$. Two products on disjoint index sets are independent, so the variance of their overall average is also $O_k(1/N)$. This works with atoms and gives simultaneous approximation for any fixed finite list of lengths. Continuity of the target coefficients in $p$ is proved below.

Let $\mathbf 1$ be the column of ones and $u=N^{-1}\mathbf 1$. Normalize $C=A/N$ and relabel rows and columns together to make $C\mathbf 1$ nonincreasing, breaking ties arbitrarily. Move the ones in each row of $A$ to the rightmost positions, preserving their number. Write $T$ for the new matrix divided by $N$.

**Lemma 3.** For each $k\ge0$, $C^k\mathbf 1\ge T^k\mathbf 1$ entrywise.

*Proof.* The rows of $T$ have nested supports, so $T^k\mathbf 1$ is nonincreasing for every $k$. For any nonincreasing vector $v$, the rightmost entries are the smallest, whence $Cv\ge Tv$. Starting at $k=0$, the claim follows by multiplying the induction hypothesis by $C$ and applying this observation to $T^k\mathbf 1$. □

Since $r_k=u^{\mathsf T} C^k\mathbf 1$, compression does not increase any run probability and preserves $p$. Let $J=\mathbf 1u^{\mathsf T}$. Both $T$ and $J-T$ are totally nonnegative: up to scaling, each square submatrix has nested right intervals decreasing down the rows, or nested left intervals increasing down the rows. Unless it has a zero row or equal rows, its row lengths must be $1,\ldots,s$ in the required order, where $s$ is its size. It is then triangular with diagonal entries one.

**Lemma 4.** The eigenvalues $\lambda_i$ of $T$ and $\mu_i$ of $J-T$, counted with algebraic multiplicity, are nonnegative real numbers. The run series after compression satisfies

$$
H_T(z)=\frac{\prod_i(1+\mu_i z)}{\prod_i(1-\lambda_i z)},\qquad
 \sum_i(\lambda_i+\mu_i)=1,\qquad
 \sum_i(\lambda_i^2-\mu_i^2)=2p-1.
$$

*Proof.* We recall the spectral argument for total nonnegativity, including singular matrices; see also [5, p. 3 of the preprint]. For a totally nonnegative matrix $B$ of rank $r>0$, put $V_{ij}=\exp(-(i-j)^2/\varepsilon)$, $\varepsilon>0$. All minors of $V$ are positive: removing positive row and column factors gives generalized Vandermonde determinants with increasing positive arguments and increasing integer exponents. They never vanish by Descartes' rule of signs, and their sign is positive by sending the largest argument to infinity and inducting on the size.

By Cauchy–Binet every minor of $VBV$ of order $1$ through $r$ is positive, since $B$ has a positive minor of each such order. Each corresponding exterior power is a positive matrix. Its eigenvalues are the products of the corresponding number of eigenvalues of $VBV$, as is seen by triangularizing over $\mathbb C$. Perron–Frobenius gives a simple positive eigenvalue of strictly greatest modulus at every order up to $r$. In decreasing order of modulus, the products of the first $j$ eigenvalues are therefore positive for $1\le j\le r$. Taking ratios gives $r$ positive eigenvalues; the rest vanish by rank. Letting $\varepsilon$ decrease to zero gives the assertion for $B$, since $V$ tends to the identity. Rank zero is immediate.

The rank-one determinant identity now gives

$$
H_T(z)=1+z u^{\mathsf T}(I-zT)^{-1}\mathbf 1
       =\frac{\det(I+z(J-T))}{\det(I-zT)}.
$$

Comparing the first two coefficients of its logarithm with those of $\log(1+z+pz^2+\cdots)$ proves the two sum identities. □

## 3. Eliminating one spectrum

**Lemma 5.** Suppose nonnegative lists $\lambda,\mu$ obey the sum identities of Lemma 4. Their product ratio dominates

$$
e^{\delta z}\prod_i(1+x_i z)\quad(p\le1/2),\qquad
 e^{\delta z}\prod_i(1-x_i z)^{-1}\quad(p\ge1/2)
$$

respectively, for some $x_i,\delta\ge0$ with $\delta+\sum x_i=1$ and $\sum x_i^2=d$.

*Proof.* Let $L=\sum\lambda_i^2$, $M=\sum\mu_i^2$. If $LM=0$ the claim is immediate. Otherwise for $0\le v\le\min(L,M)$ set

$$
s=\sqrt{1-v/L},\qquad t=\sqrt{1-v/M},\qquad
 \delta_v=1-s\sum_i\lambda_i-t\sum_i\mu_i,\qquad
 F_v=e^{\delta_v z}\frac{\prod_i(1+t\mu_i z)}{\prod_i(1-s\lambda_i z)}.
$$

Both square sums fall by $v$, preserving their difference. In the interior, differentiation gives

$$
-\frac{dF_v}{dv}=\frac{z^3}{2}F_v
 \left(\frac{s}{L}\sum_i\frac{\lambda_i^3}{1-s\lambda_i z}
      +\frac{t}{M}\sum_i\frac{\mu_i^3}{1+t\mu_i z}\right).
$$

Indeed, in the logarithmic derivative the linear terms cancel against $\delta_v'$ and the quadratic terms cancel each other. Every summand on the right has nonnegative coefficients: the factor $1+t\mu_i z$ cancels from the numerator of $F_v$. Thus $F_0\succeq F_{\min(L,M)}$ by continuity of each coefficient. The latter series has the required form since one spectrum has disappeared. □

## 4. The remaining masses

**Lemma 6.** Among nonnegative vectors $x$ of a fixed finite length with $\sum x_i=1$ and $\sum x_i^2=d$, each of

$$
\prod_i(1+x_i z),\qquad \prod_i(1-x_i z)^{-1}
$$

is minimized coefficientwise by $w(d)$, ignoring zero entries.

*Proof.* For a fixed coefficient choose a minimizer by compactness, breaking ties by minimizing $\sum x_i^3$. Suppose three positive entries are $x>y\ge u>0$ with elementary symmetric functions $S,T,Q$. We can reduce their product $Q$ while preserving $S,T$: add a small positive constant to $(v-x)(v-y)(v-u)$. The signs at $0,u,(x+y)/2,x$ are then $-,+,-,+$, so the new roots are all positive. Their sum of squares $S^2-2T$ is unchanged.

The first product cannot increase in any coefficient, since the triple contributes $1+Sz+Tz^2+Qz^3$. In the second product the triple contributes $1/D_Q$ with $D_Q=1-Sz+Tz^2-Qz^3$. If $Q'<Q$ is its new product, then

$$
\frac1{D_Q}-\frac1{D_{Q'}}=\frac{(Q-Q')z^3}{D_QD_{Q'}}
$$

has nonnegative coefficients because both triples have positive entries. But the sum of cubes of the triple, $S^3-3ST+3Q$, strictly decreases, contradicting the tie rule.

It follows that all positive entries except possibly one smallest entry coincide. With $j$ copies of the largest mass $a$ and one mass $b$ in $[0,a]$, the two constraints impose $1/(j+1)\le d\le 1/j$. Solving $ja+b=1$ and $ja^2+b^2=d$ gives $w(d)$, up to zero entries and the equivalent descriptions at the endpoints. □

*Proof of Theorem 1.* The target coefficients are continuous for $d>0$: at reciprocal integers the neighboring vectors agree up to a zero. As $d$ decreases to zero, the maximum entry of $w(d)$ is at most $\sqrt d$ and the sum of its powers of any fixed order at least two tends to zero. The formal logarithms of both products therefore tend coefficientwise to $z$, so both limits are $\exp z$.

In Lemma 5 replace the exponential by $n$ extra masses $\delta/n$, using either the direct or reciprocal product as appropriate. The square sum becomes $d+\delta^2/n$, and the product converges coefficientwise to the series in that lemma. Lemma 6 and continuity give the desired bound. Lemmas 3 and 4 thus prove it for every finite relation, and the approximation in Section 2 gives it for arbitrary inputs. The examples in Section 1 prove sharpness. □

## 5. A second proof for pairs via triangle density

Here is a separate reduction for $r_2$ that uses neither the spectral argument nor Lemma 6. By complementing the bits we may suppose $p\le1/2$, since the complementary pair probability is $1-2p+r_2$. By Section 2 take the compressed relation on $[0,1]^2$, replacing each matrix entry by a square of side $1/N$. Its indicator is nonincreasing in the first coordinate and nondecreasing in the second.

For $x<y$ the pair has no arrows, both arrows, or just $x\to y$. Let $M$ and $D$ denote the sets of pairs with no arrows and with both arrows. For $S=M,D$ set

$$
S_+(x)=\int_x^1\mathbf 1_S(x,y)\,dy,\qquad
 S_-(x)=\int_0^x\mathbf 1_S(y,x)\,dy .
$$

Then $M_+D_+=M_-D_-=0$. Indeed, if $x<y$ has no arrow and $x<z$ has two, monotonicity gives $1=f(z,x)\le f(x,y)=0$, a contradiction. The case to the left follows in the same way: if $y<x$ has no arrow and $z<x$ has two then $1=f(x,z)\le f(y,x)=0$.

Write $|S|$ for planar measure. The marginal is $p=1/2-|M|+|D|$. Conditioning on the middle sample gives

$$
r_2=\int_0^1\big(x-M_-(x)+D_+(x)\big)
                 \big(1-x-M_+(x)+D_-(x)\big)\,dx .
$$

The constant term is $1/6$. A missing pair $(x,y)$ contributes $-x-(1-y)$ to the linear terms, while a double pair contributes $(1-x)+y$. The mixed quadratic terms vanish by the disjointness above. Thus

$$
r_2=p-\frac13+F(M)+F(D),\qquad
 F(S)=\int_S (y-x)\,dx\,dy+\int_0^1 S_+(x)S_-(x)\,dx .
$$

As $|D|\le |M|$, discard all reverse arrows and fill a measurable subset of $M$ of area $|D|$ with forward arrows. This preserves $p$ and cannot increase $r_2$: the displayed identity still applies with $D$ empty, and $F$ is monotone under inclusion.

Forget the directions. The resulting symmetric relation has edge density $2p$. Every triangle on three independent points gives a directed path in their increasing order, so its probability is at most six times the new pair probability, by exchangeability. By Razborov's triangle density theorem [6, Theorem 3.1], at density $2p<1$ this probability is at least

$$
6\sum_{i<j<k} w_i w_j w_k,\qquad w=w(1-2p).
$$

Indeed, the complete multipartite graph with these part masses is the extremal construction in that theorem. The asymptotic finite-graph bound applies by sampling independent points: the edge and triangle densities converge in probability by the same overlap estimate as in Section 2. At density one the triangle probability is one. This proves exactly the coefficient bound for $z^3$; the ordered comparisons attain it.

**AI usage.** OpenAI Dot developed the arguments and drafted this note.

## References

1. V. de Valk. [The maximal and minimal 2-correlation of a class of 1-dependent 0–1 valued processes](https://doi.org/10.1007/BF02787121). Israel J. Math. 62 (1988), 181–205.

2. L. Bondesson. [On a minimum correlation problem](https://doi.org/10.1016/S0167-7152(03)00040-3). Statist. Probab. Lett. 62 (2003), 361–370.

3. V. de Valk. [One-dependent processes: two-block-factors and non-two-block-factors](https://ir.cwi.nl/pub/13206). CWI Tract 85, 1994. [Introduction, §12, questions 3 and 4, p. 22](https://ir.cwi.nl/pub/13206/13206D.pdf#page=26).

4. N. Alon and O. N. Feldheim. [A note on general sliding window processes](https://doi.org/10.1214/ECP.v19-3341). Electron. Commun. Probab. 19 (2014), no. 66, 1–7.

5. R. A. Brualdi and S. Kirkland. [Totally nonnegative (0,1)-matrices](https://doi.org/10.1016/j.laa.2009.11.021). Linear Algebra Appl. 432 (2010), 1650–1662. [Preprint](https://mural.maynoothuniversity.ie/id/eprint/1893/1/HamiltonTnn.pdf#page=3).

6. A. A. Razborov. [On the minimal density of triangles in graphs](https://doi.org/10.1017/S0963548308009085). Combin. Probab. Comput. 17 (2008), 603–618.
