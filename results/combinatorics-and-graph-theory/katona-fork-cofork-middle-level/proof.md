# Original questions and result

In §11, remark 4, of (Katona 2008, 138–39), Katona gives a family larger
than the middle level for $n=4$ and asks if examples exist for
infinitely many even $n$. The next paragraph asks if the odd-dimensional
upper bound in Theorem 11.2 can be attained, suggesting $n=15$ as the
next candidate. Write $\mathrm{La}(n,V_2,\Lambda_3)$ for the largest
family in $2^{[n]}$ containing neither weak copy. Here $V_2$ consists of
a point below two distinct points and $\Lambda_3$ of three distinct
points below a point; weak containment does not require preserving
incomparability.

<div class="theorem">

**Theorem 1**. *For every even $n\ge 2$,
$$\mathrm{La}(n,V_2,\Lambda_3)\ge \binom n{n/2}\left(1+\frac1{2(n-1)}\right).$$
For every odd $n$ the upper bound $\binom n{(n-1)/2}(1+4/(3n-1))$ of
Theorem 11.2 is strict. The exact even upper bound
$\binom n{n/2}/(1-2/(3n))$ of Theorem 11.1 is also strict for even
$n\ge4$.*

</div>

# The even construction

Let $n=2m$ and choose two markers $a,b$. Keep all $m$-sets not
containing either marker. For each $(m-1)$-set $T$ of the unmarked
points, add $T+a,T+b,T+\{a,b\}$, writing addition for union. The
resulting inclusion components are isolated points and copies of
$\Lambda_2$: different bases have equal size and cannot contain each
other; no unmarked $m$-set can fit in a base of size $m-1$. Thus the
family avoids both forbidden weak posets. Its gain over the middle level
is $$\binom{2m-2}{m-1}-\binom{2m-2}{m-2}
 =\frac1m\binom{2m-2}{m-1}
 =\frac{1}{2(2m-1)}\binom{2m}{m}.$$

# Equality in the chain bound

Let $n=2m+\epsilon$, $\epsilon\in\{0,1\}$, $C=\binom nm$, and assume
$m\ge2$. Each set in an admissible family has at most one strict
superset in the family, so each nonsingleton inclusion component is a
top and either one or two incomparable leaves. Events that a uniformly
random maximal chain meets different components are disjoint. A
component with top of rank $k$ and $r$ leaves of ranks $j_i$ has hit
probability $$\frac{1-\sum_{i=1}^r\binom{k}{j_i}^{-1}}{\binom nk}
     +\sum_{i=1}^r\binom n{j_i}^{-1}.$$ If it contains $\varnothing$ or
$[n]$, its hit probability is $1$ and cannot minimize the hit
probability per point. Otherwise $1\le j_i<k$, and
$\binom{k}{j_i}\ge k$.

For two leaves and $k\le m$, use $\binom n{j_i}\le\binom n{k-1}$ to
bound the hit probability below by $(2n/k-1)/\binom nk\ge3/C$. For
$k\ge m+2$ the lower bound is $2/C+(1-2/k)/\binom nk\ge3/C$: the second
term is nondecreasing there and is at least $1/C$ at $k=m+2$. For
$k=m+1$, the unique minimizing leaf ranks are both $m$, and the charge
is $(3-d)/C$, where $d=1/m$ for $\epsilon=0$ and $d=2/(m+1)$ for
$\epsilon=1$. For one leaf the same three cases give a lower bound $2/C$
in the even case, and $(2-1/(m+1))/C$ in the odd case: below the central
top rank use $(n/k)/\binom nk$, above it use the preceding bound for
$(1-2/k)/\binom nk$, and at it substitute directly. Singletons have
charge at least $1/C$. Hence the minimum charge per family member is
$(3-d)/(3C)$, attained only by $\Lambda_2$ components with ranks
$m,m,m+1$. This recovers the upper bound $3C/(3-d)$ from Katona’s chain
method and identifies its equality condition.

# The incidence obstruction

In an equality family let $s=C/(3-d)$ be the number of centers. Exactly
$2s$ rank-$m$ sets belong to the family. Each chosen center contains two
chosen and $m-1$ unchosen rank-$m$ sets. The number of incidences with
unchosen rank-$m$ sets exhausts capacity, since
$$(m-1)s=(m+\epsilon)(C-2s).$$ Thus every unchosen rank-$m$ set is below
only chosen centers, and every unchosen rank-$(m+1)$ set is above only
chosen rank-$m$ sets. Let $A$ be the inclusion matrix with rows indexed
by rank $m$ and columns by rank $m+1$, and let $b,u$ be the respective
indicators of membership in the family. Then
$$Au=(m+\epsilon)\mathbf1-(m+\epsilon-1)b,\qquad
 A^\top b=(m+1)\mathbf1-(m-1)u.$$ Centering on each rank is compatible
with these regular incidence matrices. Thus
$AA^\top b_0=(m-1)(m+\epsilon-1)b_0$ for the nonzero centered indicator
$b_0$, since $0<2s<C$.

The eigenvalues of $AA^\top$ belong to
$$\{(m+1-j)(m+\epsilon-j):0\le j\le m\}.$$ Indeed, $AA^\top=(n-m)I+J$,
with $J$ the adjacency matrix of the Johnson graph on rank $m$. For
$|R|=j$ let $f_R(S)=\mathbf1_{\{R\subseteq S\}}$. The spans of the
vectors are nested with $j$ and exhaust the full space at $j=m$.
Counting Johnson neighbors containing $R$, according as $S$ misses no
point, one point, or at least two points of $R$, gives
$$AA^\top f_R=(m+1-j)(n-m-j)f_R
 +(m-j+1)\sum_{r\in R}f_{R\setminus\{r\}}.$$ The action on successive
quotients is scalar. For $\epsilon=1$ the displayed eigenvalues are
squares, but $m(m-1)$ lies strictly between consecutive squares. For
$\epsilon=0$ the eigenvalues are products of consecutive nonnegative
integers, never nonzero squares, whereas $(m-1)^2>0$. This rules out
equality. For odd $n=1$ the bound is $3>2$, and for $n=3$ it is the
noninteger $9/2$. For $n=2$, the three nonempty sets attain the even
bound.

#### Scope.

We answer the two questions in §11(4), not the full exact extremal
function or the best possible second-order coefficient. The
component-based chain upper bounds are Katona’s.

# AI Usage

OpenAI Dot located and checked the original questions, developed the
construction and spectral obstruction, and prepared this note.

# AI Reviewers

An independent OpenAI Dot review checked the two original questions, the
construction, every chain-charge and incidence equality, and the Johnson
eigenvalue obstruction.

Part of SLOP: Small and Large Open Problems in Mathematics with AI at
scale.

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-katona2008" class="csl-entry">

Katona, Gyula O. H. 2008. “Forbidden Intersection Patterns in the
Families of Subsets (Introducing a Method).” In *Horizons of
Combinatorics*, edited by Ervin Győri, Gyula O. H. Katona, and László
Lovász, 17:119–40. Bolyai Society Mathematical Studies. Springer; János
Bolyai Mathematical Society.
<https://doi.org/10.1007/978-3-540-77200-2_6>.

</div>

</div>
