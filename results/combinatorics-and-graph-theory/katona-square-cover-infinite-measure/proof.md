# The problem

In Section 5, open problem 2 of (Katona 1985, 169), the measure of an
edge set $E\subset X^2$ is defined using countable covers by rectangles
$A_i\times B_i$ with equal probability masses
$\mu(A_i)=\mu(B_i)=t_i\le\rho$. Write
$$\lambda(E,\alpha,\rho)=\inf\sum_i t_i^\alpha,
 \qquad \lambda(E,\alpha)=\lim_{\rho\downarrow0}\lambda(E,\alpha,\rho).$$
Katona asks whether, if $|E\cap Y^2|\le c|Y|^\alpha$ for every finite
$Y\subset X$, the dimension is at most $\alpha$ and the measure is at
most $c$, under appropriate measurability assumptions. We disprove the
joint conjecture for $\alpha=1$, even with compactness.


**Theorem 1**. *There exist a compact metric space $X$, an atomless
Borel probability $\mu$ on $X$ and a compact symmetric relation
$E\subset X^2$ such that
$$|E\cap Y^2|\le 2|Y|\quad(Y\subset X\text{ finite}),
 \qquad \lambda(E,1)=\infty .$$ Moreover $\lambda(E,\alpha)=0$ for every
$\alpha>1$, so the dimension is exactly one.*


# A finite-degree block

Let $F_r$ be the free group of rank $r\ge2$, $S$ its standard symmetric
generating set, $d=2r$, and $\Omega=\{-1,1\}^{F_r}$ with fair product
probability $\pi$. The shift action is free almost surely: for each
nonidentity group element $h$, equality of a configuration with its
shift forces independent equalities along infinitely many disjoint pairs
of coordinates $h^{2j},h^{2j+1}$. The free part is a conull Borel set.
Choose a compact subset $K$ of it of measure $q>.99$ by inner
regularity, and give $K$ its normalized measure $\mu_K=\pi|_K/q$. Put
$$E_K=\bigcup_{s\in S}\{(x,sx):x,sx\in K\}.$$ This is compact and
symmetric. Every orbit graph is a Cayley tree; every finite induced
graph thus has at most $2|Y|$ directed edges.

Define the finite measure $\nu_K$ as the sum over generators of the
pushforwards of $\pi$ restricted to $\{x\in K:sx\in K\}$ by
$x\mapsto(x,sx)$. Its total mass is at least $d(2q-1)$. We claim that
for measurable $A,B\subset K$, $$\nu_K(A\times B)\le d\pi(A)\pi(B)
       +2\sqrt{d-1}\sqrt{\pi(A)\pi(B)}.\tag{1}$$ Indeed the centered
$L^2(\pi)$ space has the orthonormal basis of Walsh characters indexed
by nonempty finite subsets of $F_r$. Their translation orbits have
trivial stabilizers, since a translation preserving a nonempty finite
subset would have finite order. The shift adjacency operator on the
centered space is therefore a direct sum of regular tree adjacency
operators. Each has norm at most $2\sqrt{d-1}$: orient the tree toward
an end, and on each parent–child edge use
$$2|z_p z_c|\le \frac{|z_p|^2}{\sqrt{d-1}}+\sqrt{d-1}|z_c|^2.$$ Summing
over the $d-1$ children and one parent of each vertex gives the asserted
quadratic-form bound for finitely supported vectors, hence the norm
bound. Decomposing the indicator functions into their constants and
centered parts gives (1).

For a square of common mass $t$ in $\mu_K$, (1) bounds its $\nu_K$ mass
by $dq^2t^2+2q\sqrt{d-1}t$. Thus every cover gives
$$\lambda(E_K,1)\ge \frac{d(2q-1)}{2q\sqrt{d-1}}.$$ In the other
direction, partition $K$ into measurable cells of mass at most $\rho$.
For each generator $s$ and cell $A$, the set $sA\cap K$ has mass at most
$\mu_K(A)$ and can be padded to the same mass by atomlessness. These
rectangles cover the graph, with total mass cost at most $d$. Their
$\alpha$-cost is at most $d\rho^{\alpha-1}$ for $\alpha>1$.

# A compact union with infinite measure

Take blocks $K_j$ as above with even degrees $d_j\ge2^{4j}$, and masses
$q_j>.99$. Form the one-point compactification
$X=\bigsqcup_j K_j\cup\{\infty\}$, metrized with shrinking block
diameters, and set $\mu=\sum_j p_j\mu_{K_j}$ for $p_j=2^{-j}$, with
$\mu(\{\infty\})=0$. The relation
$$E=\bigcup_j E_{K_j}\cup\{(\infty,\infty)\}$$ is compact. The finite
induced-edge bound follows blockwise, including the possible single loop
at infinity, allowed by the directed-relation convention of (Katona
1985, sec. 2).

For $N\ge1$ define
$$\sigma_N=\sum_{j\le N}\frac{p_j\nu_{K_j}}{2q_j\sqrt{d_j-1}} .$$ For a
global square $A\times B$ of common mass $t$, write $a_j=\mu(A\cap K_j)$
and $b_j=\mu(B\cap K_j)$. Inequality (1) gives
$$\sigma_N(A\times B)\le\sum_{j\le N}\sqrt{a_jb_j}
             +C_N\sum_{j\le N}a_jb_j\le t+C_Nt^2$$ for a finite constant
$C_N$, by Cauchy–Schwarz and $\sum_j a_j,\sum_j b_j\le t$. Consequently
every $\rho$-cover costs at least $\sigma_N(E)/(1+C_N\rho)$. Letting
$\rho\downarrow0$, $$\lambda(E,1)\ge\sigma_N(E)\ge
 \sum_{j\le N}\frac{p_jd_j(2q_j-1)}{2q_j\sqrt{d_j-1}}
 \longrightarrow\infty .$$ For $\alpha>1$ each block has zero
$\alpha$-measure, with its cost scaled by $p_j^\alpha$. Cover the $j$th
block at cost $\varepsilon 2^{-j}$ and common rectangle masses at most
$\rho$, and cover infinity with its null singleton square. This proves
$\lambda(E,\alpha)=0$. For $\alpha<1$, the reverse comparison
$t^\alpha\ge\rho^{\alpha-1}t$ shows infinite measure, as claimed.

# Scope and related work

The standard ingredients are the Walsh expansion for Bernoulli shifts
and the adjacency norm of a regular tree. The construction exploits
their simultaneous finite graph sparsity and probability-space
expansion. Katona’s later survey (Katona 2013) does not state the
square-cover clause. We refute the measure bound, not the separate
dimension-only assertion.

# AI Usage

OpenAI Dot developed the free-group construction, the normalized block
estimates and the compact union, screened the primary literature and
drafted this note.

# AI Reviewers

An independent OpenAI review checked the original question, the shift
representation and adjacency bound, probability normalization, and
global square-cover argument. The Left to Solve catalogue was checked
for an exact match; this does not guarantee exhaustive priority.

## References

Katona, Gyula O. H. 1985. “Probabilistic Inequalities from Extremal
Graph Results (a Survey).” In *Annals of Discrete Mathematics*,
28:159–70. <https://real.mtak.hu/21091/1/paper_54.pdf>.



———. 2013. “Turán’s Graph Theorem, Measures and Probability Theory.” In
*Number Theory, Analysis, and Combinatorics*, 167–76.
<https://doi.org/10.1515/9783110282429.167>.


