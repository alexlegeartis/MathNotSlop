# The questions

Brandenberg, González Merino, Jahn and Martini [@bgmjm16 Open
Question 3.1, p. 3 of the preprint] asked whether every convex body that
is simultaneously complete and reduced with respect to a gauge body is
necessarily of constant width. They answered affirmatively for simplices
(Theorem 3.8) and for convex bodies with a smooth extreme point
(Theorem 3.18). The assertion was already known in normed planes and
Euclidean spaces. The survey of He, Martini and Wu [@hmw23 Section 6]
reiterates the general question.

For a centrally symmetric convex unit ball $C\subset\mathbb R^d$ with
nonempty interior, define the width of a convex body $P$ in direction
$u\ne0$ by $$b_u(P,C)=\frac{h_{P-P}(u)}{h_C(u)},\qquad
 h_X(u)=\max_{x\in X}\langle u,x\rangle.$$ The minimum of the widths is
$w(P,C)$, and their maximum is the diameter $\operatorname{diam}_C(P)$:
the latter equals the smallest $\lambda$ such that
$P-P\subset\lambda C$. A body is complete if every proper superset has
larger diameter, and reduced if every properly contained convex body has
smaller minimum width. It has constant width if all its widths coincide.

::: theorem
**Theorem 1**. *There exists a six-vertex polytope $P\subset\mathbb R^3$
and a centrally symmetric rational polyhedral unit ball $C$ for which
$P$ is both complete and reduced, while
$$\operatorname{diam}_C(P)=1,\qquad w(P,C)=\frac{21}{22}.$$ In
particular, Open Question 3.1 of [@bgmjm16] has a negative answer
already for ordinary norms in three dimensions.*
:::

# A facet-and-vertex construction

Let $P$ be a full-dimensional polytope, let $D=P-P$, and enumerate all
its outward facet normals $n_j$ (not necessarily unit). Write
$W_j=h_D(n_j)>0$. Suppose that for each vertex $p_i$ there is a
direction $u_i$ uniquely maximized at $p_i$, and a point $q_i\in P$
minimizing $u_i$, such that
$$\big|\langle n_j,z_i\rangle\big|\le\frac{W_j}{t}
 \quad\text{for all }i,j,\qquad z_i=p_i-q_i,
 \tag{1}$$ for a common $t>1$. Define the symmetric polytope
$$C=tD\cap\bigcap_j\{x:|\langle n_j,x\rangle|\le W_j\}.
 \tag{2}$$ Since $D\subset C\subset tD$, this is a full-dimensional
centrally symmetric convex unit ball. Its support in each $n_j$ is
precisely $W_j$, by the two inclusions $D\subset C$ and
$C\subset\{x:|\langle n_j,x\rangle|\le W_j\}$. Hence the maximum
directional width of $P$ is exactly $1$.

The body $P$ is complete: for any $y\notin P$ there is a facet
inequality $\langle n_j,y\rangle>h_P(n_j)$. Choose $x\in P$ attaining
$\min_{p\in P}\langle n_j,p\rangle$. Then
$\langle n_j,y-x\rangle>W_j=h_C(n_j)$, so $y-x\notin C$, and the
diameter of any superset of $P$ containing $y$ is greater than $1$.

For reducedness, first observe $b_u(P,C)\ge1/t$ for all $u$ since
$C\subset tD$. The vector $tz_i$ belongs to $C$ by (1); moreover
$\langle u_i,z_i\rangle=h_D(u_i)$. We conclude
$$h_C(u_i)=t h_D(u_i),\qquad w(P,C)=1/t.$$ Thus every vertex $p_i$ is
uniquely exposed in a direction attaining minimum width. This property
gives reducedness directly (cf. [@lassakmartini14 Theorem 2]). In fact,
any proper convex body $P'\subsetneq P$ omits at least one vertex $p_i$,
and compactness and uniqueness imply
$$h_{P'}(u_i)<h_P(u_i),\qquad h_{P'}(-u_i)\le h_P(-u_i).$$ It follows
that $w(P',C)\le b_{u_i}(P',C)<1/t$. This proves the claimed general
construction.

# The explicit six-vertex polytope

Take $P=\operatorname{conv}\{p_0,\ldots,p_5\}$, with
$$\begin{array}{c|rrr}
 i&\multicolumn{3}{c}{p_i}\\ \hline
 0&2&1&-2\\
 1&1&2&2\\
 2&2&-1&2\\
 3&-2&2&-2\\
 4&-2&1&2\\
 5&0&-1&-2
\end{array}$$ The determinant of $p_1-p_0,p_2-p_0,p_3-p_0$ is $-44$, so
$P$ is full-dimensional. Table 3 verifies that all six displayed points
are vertices. For each $i$ put $q_i=(p_a+p_b)/2$ using the corresponding
row.

   $i$   $(a,b)$    $u_i$               0     1     2     3     4    5
  ----- --------- ------- ---- ---- ----- ----- ----- ----- ----- ----
    0     (3,4)         9    4    1    20    19    16   -12   -12   -6
    1     (2,5)         2    7   -1    13    14    -5    12     1   -5
    2     (3,4)         3   -4   -1     4    -7     8   -12   -12    6
    3     (2,5)        -2    5    1    -1    10    -7    12    11   -7
    4     (0,1)        -9   -5   -1   -21   -21   -15    10    11    7
    5     (0,1)        -3   -7    1   -15   -15     3   -10     1    5

  : Integer normal $u_i$, minimizing pair $(a,b)$, and the six dot
  products $\langle u_i,p_k\rangle$ in order. The maximum is uniquely at
  $i$ in every row.

The eight facet normals and supporting triples are given in Table 4. For
each row, the three indicated vertices are precisely the maximizers of
the displayed normal. They are noncollinear because they are vertices.
These are all the facets: a three-dimensional convex polytope with six
vertices has at most $2\cdot6-4=8$ facets by Euler's formula.

   Facet    $n_j$             $W_j$   $\max_i|\langle n_j,2z_i\rangle|$
  ------- ------- ---- ---- ------- -----------------------------------
    012         6    2    1      22                                  42
    013         4   16   -3      44                                  84
    025         2   -2   -1      12                                  22
    035         0    0   -1       4                                   4
    124         0    0    1       4                                   4
    134        -4   12    3      44                                  84
    245        -2   -4    1      12                                  22
    345        -6   -4   -1      22                                  42

  : All facet normals, their maximizing triples, widths, and maximum
  absolute products with the six doubled vectors $2z_i$.

The doubled difference vectors $2z_i=2p_i-p_a-p_b$ are, respectively,
$$\begin{gathered}
 (8,-1,-4),\quad(0,6,4),\quad(8,-5,4),\\
 (-6,6,-4),\quad(-7,-1,4),\quad(-3,-5,-4).
\end{gathered}$$ Table 4 gives the exact value
$$\max_{i,j}\frac{|\langle n_j,z_i\rangle|}{W_j}
 =\frac{21}{22}.$$ Therefore the condition (1) is satisfied with
$t=22/21$. Apply (2). This proves the theorem with the claimed width and
diameter. All arithmetic in the two tables is integer arithmetic; the
accompanying verifier checks the full facet list, the six unique maxima,
and the 48 slab inequalities.

# The related asymmetry question

The same example also refutes [@bgmjm16 Open Question 3.11, p. 6 of the
preprint]. That question asks whether a complete and reduced
Minkowski-centered body $K$ necessarily satisfies
$$\left(1+\frac1{s(K)}\right)
 \operatorname{conv}(K\cup(-K))\subset w(K,C)C,$$ where $s(K)$ denotes
the Minkowski asymmetry. The authors explicitly point out that a
positive answer would imply a positive answer to Question 3.1.

Here is a direct counterexample to the inclusion. Translate our polytope
$P$ by any Minkowski center to obtain $K$, so $0\in\operatorname{int}K$
and $s=s(K)$ is the smallest factor for which $-K\subset sK$. The facet
normals are unchanged. At least one facet satisfies
$h_K(-n_j)=s h_K(n_j)$, because otherwise all the finitely many facet
inequalities would allow strictly decreasing $s$. Choose $v\in K$
minimizing $\langle n_j,v\rangle$. Then
$$\left\langle n_j,\left(1+\frac1s\right)v\right\rangle
 =-(s+1)h_K(n_j)=-W_j.$$ The vector appearing here belongs to
$(1+1/s)\operatorname{conv}(K\cup(-K))$, but not to $(21/22)C$: the
latter is contained in the strictly narrower slab
$|\langle n_j,x\rangle|\le(21/22)W_j$. This proves the failure of the
proposed containment.

# Scope

Both original questions have full negative answers, with one shared
construction. We make no claim about the smallest possible number of
vertices, the optimal width-to-diameter ratio over all norms, or
strictly convex or smooth norms. Targeted searches and the 2023 survey
[@hmw23] identified the known positive special cases but no matching
general counterexample.
