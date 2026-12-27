::: slopquestion
Find explicit formulas for the elementary and/or the homogeneous coefficients of the extended Eulerian symmetric functions.
:::

Let $\lambda\vdash n$ have multiplicity $m_d$ of part $d$ and length $k$. The coefficient $a_\lambda(c)$ is the sum over increasing ordered rooted trees on $[n+1]$ whose positive outdegrees have multiset $\lambda$, of $\prod_{j=1}^n c_{\operatorname{lev}(j)}$. Here the level of $j$ counts children of vertices numbered less than $j$ whose labels exceed $j$; it is not graph depth.

# An explicit positive formula

For $n=0$, put $a_\varnothing=1$. Otherwise take arrays $U_{a,d}\in\mathbb Z_{\ge0}$ with column sums $m_d$, indexed by $a\ge0$, $m_d>0$ and $a+d-1\le n-k$. Let $H$ be the maximum of $a+d-1$ on their support, and define $$D_0=0,\quad D_h=\sum_{a<h\le a+d-1}U_{a,d}\quad(1\le h\le H),
 \qquad
 v_h=D_h+\sum_dU_{h,d}.$$ Retain arrays with every $D_h>0$ for $1\le h\le H$ (vacuous for $H=0$). Then $$\begin{split}
 a_\lambda(c)&=\sum_U M(U)\prod_{h=0}^H((h+1)c_h)^{v_h},\\
 M(U)&={v_0\choose(U_{0,d})_d}
 \prod_{h=1}^H {v_h-1\choose D_h-1,(U_{h,d})_d}.
\end{split}$$ This is a nonrecursive finite product sum, not a path or tree enumeration. The array count is at most $(n-k+1)^k$ by distinguishing the $k$ upward-or-level steps; for fixed length $k$ it is polynomial in $n$.

# Proof by last exits

Processing labels in order, begin with a root slot and place each vertex into a currently empty ordered child slot, then declare its own $d_j$ child slots. If $h_j=\sum_{i\le j}(d_i-1)$, there are $1+h_j$ slots after vertex $j$. Successful words have $h_j\ge0$ for $j\le n$, $h_n=0$, and last vertex $n+1$ of degree zero. Each degree word gives exactly $\prod_{j=1}^n(1+h_{j-1})$ ordered trees. Its level statistic at $j$ is $h_{j-1}$, the number of earlier vertices' empty slots after placing $j$ and before declaring new ones. Thus the original tree/path result [@psz] yields weight $\prod_{j=1}^n((1+h_{j-1})c_{h_{j-1}})$.

The first $n$ steps form a nonnegative closed walk from height zero, with upward or level jumps $d-1$ of multiplicity $m_d$ and down steps $-1$. Given $U_{a,d}$ departures of type $d$ at height $a$, crossings of each cut between $h-1$ and $h$ balance, forcing the down counts to be $D_h$. The maximum height cannot exceed total upward displacement $n-k$. All intermediate down counts must be positive. Conversely the directed multigraph from these arrays has equal indegree and outdegree everywhere, with $n$ edges and all positive heights connected to zero by down edges.

Record at each height the ordered list of successive outgoing step types in a closed walk. At every positive height its last departure must be down: a loop or upward jump would require a later return and departure to end at zero, because down steps have size one. Conversely choose any lists with exactly these step counts and final down at each positive height. Following their entries successively from zero cannot run out at a positive height by balance. If it stops at zero leaving residual entries, the residual graph is balanced. At any positive height with an unused departure its final down remains unused, forcing unused incoming and hence outgoing at the preceding height. Iteration reaches zero, contradicting termination there. Thus all entries are consumed, and the walk recovers the lists uniquely. Parallel entries of the same type are indistinguishable. The number of lists is exactly $M(U)$. This specialized last-exit argument, related to the classical BEST enumeration [@best], proves the formula.

# Homogeneous coefficients

Write $b_\mu(c)$ for the coefficient of $h_\mu$. For partitions $\lambda,\mu\vdash n$ let $$C(\lambda,\mu)=\sum_B\prod_i {\sum_j B_{ij}\choose (B_{ij})_j},$$ where $B_{ij}\ge0$, $\sum_j jB_{ij}=\lambda_i$ and $\sum_i B_{ij}=m_j(\mu)$, with rows indexed by the parts of $\lambda$. The classical identity $E(t)H(-t)=1$ expands $e_r$ over compositions of $r$ with sign $(-1)^{r-\ell}$. Grouping the ordered compositions for all rows by their joint multiplicities gives $$b_\mu(c)=(-1)^{n-\ell(\mu)}\sum_{\lambda\vdash n} C(\lambda,\mu)a_\lambda(c).$$ Together these give both requested formulas. For example $a_{(n)}=n!\prod_{h=0}^{n-1}c_h$, $a_{(1^n)}=c_0^n$, and $a_{(2,1)}=4c_0^2c_1+4c_0c_1^2$. A symbolic enumeration of all increasing ordered trees through $n=7$ matched the formula for every partition and level monomial; the proof itself is independent of enumeration.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the last-exit occupancy formula and verified small cases by exact symbolic enumeration. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot checked the literal original level definition, all slot counts, last-exit sufficiency and the composition conversion.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
