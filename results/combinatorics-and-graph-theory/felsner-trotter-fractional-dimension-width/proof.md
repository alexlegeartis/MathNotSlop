# The original questions

Felsner and Trotter (Felsner and Trotter 1994, Conjecture 10.2, p. 116) made two claims:

1.  Given $\varepsilon>0$, for all sufficiently large $w$ there is a poset $P$ with $w-\varepsilon<\operatorname{fdim}(P)<w=\operatorname{width}(P)$.

2.  For each fixed $w\ge2$ there is $\varepsilon_w>0$ such that all width-$w$ posets with $\operatorname{fdim}(P)<w$ have $\operatorname{fdim}(P)\le w-\varepsilon_w$.

Both appear in Ubale’s 2025 survey (Ubale 2025). The fractional dimension of a finite poset is the least $d$ admitting a probability distribution on its linear extensions under which $y$ precedes $x$ with probability at least $1/d$ for every ordered incomparable pair $(x,y)$.



**Theorem 1**. *For integers $w\ge3$ and $k\ge2$, there is a poset $P_{w,k}$ of width $w$ such that $$w-\frac1k\le\operatorname{fdim}(P_{w,k})<w.$$*



# The cyclic construction

Set $N=wk-1$, and partition the labels $0,\ldots,N-1$ into $w$ consecutive cyclic blocks, indexed by $c=0,\ldots,w-1$. All have length $k$ except the last, which has length $k-1$. A label $ck+i$ gives elements $x_c(i)$ and $y_c(i)$. In each block the $x$’s form a chain ordered by decreasing index, as do the $y$’s. There are no mixed-block comparisons within either type and no $y$ below $x$. Define the remaining strict comparisons by $$x_c(i)<y_d(j)\quad\Longleftrightarrow\quad
\begin{cases}
 i>j & d=c,\\
 i\ge j & d=c-1\pmod w,\ c\ne0,\\
 i>j & d=w-1,\ c=0,\\
 \text{always} & d\notin\{c,c-1\pmod w\}.
\end{cases}$$ The thresholds are monotone in the two within-block orders: increasing the lower index $i$ or decreasing the upper index $j$ preserves a comparison. This checks transitivity. Putting the $x$-chain of block $c$ below the $y$-chain of block $c+1$ gives a cover by $w$ disjoint chains. One $x$ from each block is an antichain, so the width is exactly $w$.

# A lower bound from incompatible reversals

Use $x_u,y_u$ for the elements with cyclic label $u$. Each $(x_u,y_u)$ is incomparable. The reversals at labels $u,v$ cannot both occur in one linear extension if $x_u<y_v$ and $x_v<y_u$, since those two comparisons and the two reversals make a cycle.

The two comparisons hold exactly when both cyclic distances between the labels are at least $k$. In the same block, one comparison always fails and the within-block distance is less than $k$. Between consecutive blocks with local indices $i,j$, in that order, the forward distance is $k+j-i$, or $k-1+j-i$ across the last-to-first seam. The opposite distance is automatically at least $k$. Thus both distances reach $k$ exactly when $j\ge i$, strictly $j>i$ at the seam. These are the displayed comparison thresholds; the other comparison is automatic. For nonneighboring blocks both distances are at least $k$: even a shortest intermediate block of length $k-1$ requires at least $k$ steps to pass through. Both comparisons are then automatic.

Any label set with no incompatible pair has size at most $k$. Translate one chosen label to $0$ modulo $N$. All others lie within $k-1$ sites to one side or the other. A label $a$ steps left and a label $b$ steps right have one distance $a+b\le2k-2$ and the other $N-a-b\ge k+1$. They are compatible only if $a+b\le k-1$. Taking the two extreme flanks shows that the entire set lies in $k$ consecutive sites; the one-flank case is immediate. Therefore at most $k$ designated pairs can be reversed in one linear extension. Taking expectations for a distribution witnessing fractional dimension $d$ gives $N/d\le k$, as required.

# Why equality with width is impossible

Felsner and Trotter (Felsner and Trotter 1994, Theorem 6.3) proved that a poset of width $w\ge3$ has fractional dimension strictly less than $w$ unless it contains the standard example $S_w$. In $S_w$ the minima and maxima form two $w$-element antichains, with all cross-comparisons present except for one missing perfect matching.

Suppose $P_{w,k}$ contained an induced $S_w$. Each of its two antichains would meet each physical chain once. Each minimum would lie below $w-1\ge2$ maxima, hence below at least one on a different physical chain. It must be an $x$, since a $y$ is not below anything on another physical chain. Dually every maximum must be a $y$. Thus write the minima and maxima as $x_c(i_c),y_c(j_c)$ for $c=0,\ldots,w-1$.

The missing matching can only assign an $x$ to a $y$ of its own or previous block. If one assignment uses the previous block, that block’s own $y$ is consumed, forcing another previous-block assignment; iterating shows all use the previous block. Otherwise all use their own blocks.

- If each missing comparison is in its own block, $i_c\le j_c$, but the previous-block comparisons require $i_c\ge j_{c-1}$, strictly at $c=0$. This gives $i_c\ge i_{c-1}$ cyclically with one strict step.

- If each missing comparison is to the previous block, $i_c<j_{c-1}$ except that $i_0\le j_{w-1}$ is allowed. The own-block comparisons require $i_c>j_c$, so $i_c<i_{c-1}$ cyclically.

Both are impossible. The theorem follows. Letting $k\to\infty$ proves the first clause at every $w\ge3$ and disproves the second at each such width. At width two the premise of the second clause is vacuous: an incomparable pair requires both directions, while dimension is at most width.

# Related work

The strict upper bound from an excluded standard example is the theorem of Felsner and Trotter cited above. Leimich and Reuter (Leimich and Reuter 1999) computed the fractional dimensions of selected members of the three-dimensional irreducible families. Here the width is fixed but arbitrary, and the error bound tends to zero. We do not determine the exact fractional dimension of $P_{w,k}$ for general $w,k$.

# AI Usage

An OpenAI research agent located the historical source, developed the cyclic-chain construction, and checked the literature. The proof uses no computation.

# AI Reviewers

A separate OpenAI reasoning pass checked the chain orders and transitivity, the cyclic conflict calculation, the interval bound for nonconflicting pairs, the exclusion of $S_w$, and the use of Theorem 6.3. No Lean formalization is claimed.





Felsner, Stefan, and William T. Trotter. 1994. “On the Fractional Dimension of Partially Ordered Sets.” *Discrete Mathematics* 136: 101–17. <https://doi.org/10.1016/0012-365X(94)00109-V>.





Leimich, Utz, and Klaus Reuter. 1999. “The Fractional Dimension of Subsets of Boolean Lattices and of Cartesian Products.” *Discrete Mathematics* 201: 157–70. <https://doi.org/10.1016/S0012-365X(98)00317-3>.





Ubale, Vaibhav V. 2025. “A Survey of Dimension of Posets.” *International Journal of Mathematics and Computer Research* 13 (1). <https://ijmcr.in/index.php/ijmcr/article/download/852/679>.




