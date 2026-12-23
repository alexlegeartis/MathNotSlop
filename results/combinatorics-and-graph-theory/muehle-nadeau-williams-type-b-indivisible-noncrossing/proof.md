# Original conjectures

These are Conjectures 8.5 and 8.6 in (Mühle, Nadeau, and Williams 2019, 2019 v1, p. 19) and Conjectures 8.2 and 8.3 in the final article (Mühle, Nadeau, and Williams 2020, 2020, p. 21). We count weak $q$-element multichains, consistently with $Z_P(q+1)$ for the zeta polynomial. The first preprint version mistakenly attached a shift to the displayed zeta formula; the final version corrects it. The type-A conjectures of the first version are not part of this note.

Put $N=kn$. Order the signed letters as on the long negative cycle $$c=(1\,\cdots\,N\,{-1}\,\cdots\,{-N}).$$ A positive signed cycle of size $L$ projects to an ordinary $L$-cycle on absolute values and acts as two opposite $L$-cycles on the signed letters. A negative cycle of size $L$ projects to an ordinary $L$-cycle and acts as one $2L$-cycle. The reference factorization groups the simple reflections into one negative $k$-cycle and $n-1$ positive $(k+1)$-cycles. We show that its orbit consists of all such factorizations of $c$, in any order. We count the prefixes using the ordinary absolute order of $B_N$, not a separately defined order.

# Unique signed lifts and the orbit

Let $\bar g$ be the permutation of absolute values and let $b(g)$ be the number of negative cycles. Transposition length on $N$ letters is denoted by $\ell_A$, on $2N$ letters by $\ell_2$, and reflection length in $B_N$ by $\ell_B$. Then $$\ell_B(g)=\ell_A(\bar g)+b(g),\qquad
 \ell_2(g)=2\ell_A(\bar g)+b(g).$$ The second formula follows by counting cycles. The first follows from the codimension of the fixed space and the fact that a positive $L$-cycle uses $L-1$ reflections, while a negative one uses $L$. In any length-additive signed factorization of $c$, the projected lengths sum to at least $N-1$, and the total number of negative cycles is odd. Since the signed lengths sum to $N$, there is exactly one negative cycle and the projected product is length additive.

Conversely, take a length-additive factorization of $\bar c$ and designate one ordinary cycle in one factor as negative, all others positive. Before imposing the product, there are $2^{N-1}$ sign assignments: a cycle of length $L$ has $2^{L-1}$ assignments with its chosen parity. Simultaneous conjugation by diagonal signs acts freely modulo the global sign scalar, since commuting with all projected factors forces a diagonal sign to be constant on the orbits of their transitive product. Thus the assignments form one orbit. Their products also form one free orbit of this size, consisting of the negative lifts of $\bar c$. Consequently there is a unique lift whose product is $c$. It is length additive and varies equivariantly under Hurwitz moves.

For $k\ge2$, the projected factors are cycles of lengths $k,k+1,\ldots,k+1$. We recall a fixed-product form of the genus-zero transitivity argument. For any prescribed order of the cycle lengths $L_i$, Riemann existence realizes the tuple with product $\bar c$ as the monodromy of a connected branched cover, with one point over infinity and precisely one ramification point of index $L_i$ over each finite branch value. Riemann–Hurwitz gives genus zero since $\sum_i(L_i-1)=N-1$, so the cover can be taken as a monic centered polynomial. At a sufficiently large basepoint the sheets are labelled by their distinct asymptotic phases. The labellings having the prescribed long cycle differ by its rotations, all of which arise from the $N$ monic normalizations by rotating the source coordinate.

The ordered critical points $z_i$ of these polynomials, with $\sum_i(L_i-1)z_i=0$, and an additive constant give an affine parameter space through the derivative $N\prod_i(z-z_i)^{L_i-1}$. The locus of distinct critical points and values is the complement of a polynomial zero set and is path connected: on the complex line through two good points one avoids finitely many excluded points. Join two polynomials realizing tuples over the same finite branch-value configuration by such a path. Its critical values give a braid. The labels at infinity stay fixed (take the basepoint large uniformly along the compact path), so the induced Hurwitz moves connect the exact tuples, not just their simultaneous conjugacy classes. Swapping factor positions allows all orders. This is the classical pure-cycle monodromy mechanism; compare (Lando and Zvonkin 2004; Liu and Osserman 2008). The unique signed lift now transfers transitivity.

In the ordinary cycle count there are $N^{n-1}$ tuples for each distinguished position, by the mixed cycle formula of Goulden–Jackson (Goulden and Jackson 1992; Krattenthaler and Müller 2010). Thus the orbit has $nN^{n-1}=k^{n-1}n^n$ tuples. For $k=1$, use the classical Hurwitz transitivity on reduced reflection factorizations of the type-B Coxeter element (Bessis 2003). If $n\ge2$ the count is $n$ slots for the negative singleton, $N$ choices for its marked absolute value and $N^{N-2}$ reduced ordinary transposition factorizations. For $n=1$ there is just one tuple, for every $k$.

# The prefix criterion

Call a signed permutation admissible if its positive cycle sizes are $1\bmod k$, and its negative cycle sizes $0\bmod k$. For $w\le_B c$, write $K=w^{-1}c$. Then $w$ lies in the prefix set $P$ if and only if $w$ and $K$ are both admissible. Indeed, expand the projected pure cycles in either half of a prefix factorization into transpositions. Each step joins cycles, so each factor lies within one final component, whose number of joins is its size minus one. Each positive pure factor contributes $k$ joins, and the one possible negative pure factor contributes $k-1$. Parity of the signed product on a component determines whether it is positive or negative. Conversely, on a positive component of size $1+kr$ factor into $r$ overlapping consecutive $(k+1)$-cycles. A negative component of size $kr$ has a grouped factorization into a negative $k$-cycle and $r-1$ positive $(k+1)$-cycles. The counts are forced by length and there is exactly one negative component between $w$ and $K$. These refinements concatenate into the orbit.

We need a local form of this condition. Draw the cycles in circular order on the $2N$ signed letters; a forward gap is *short* when its length is at most $N$. Then $w\in P$ if and only if $w$ is admissible and all its short gaps are $1\bmod k$.

To prove this, note first that $w,K$ are noncrossing permutations on the $2N$ letters, since their $\ell_2$-lengths add to $2N-1$. Conversely a signed element in this ordinary noncrossing interval lies in the signed interval: projected lengths add to at least $N-1$, and the odd total negative count forces equality and exactly one negative cycle. The same length argument embeds any signed absolute chain below $c$ into the ordinary interval.

Make the bipartite incidence graph of the $w$-cycles and $K$-cycles, with the edge $x$ joining the two cycles containing $x$. It is connected since $wK$ acts transitively; it has $2N+1$ vertices and $2N$ edges by the length equality, hence is a tree. Root it at the unique negative cycle, the only vertex fixed by the antipodal involution. Every subtree including its parent edge is disjoint from its opposite and has at most $N$ edges. Thus forward branches, including their first edge, have at most $N$ edges, and a rootward branch has more than $N$.

The branch through $x$ at a $w$-vertex has size equal to the forward gap from $x$ to $w(x)$. Its edge-label set is $K$-invariant. Under $c=wK$ it has a sole exit at the predecessor of $w(x)$ and a sole entry at $x$: only this $w$-cycle crosses the cut in the tree. Thus it consists precisely of consecutive labels from $x$ up to but not including $w(x)$. A singleton has a whole-circle branch and no short gap. Therefore short gaps correspond exactly to forward branches at the $w$-vertices.

If both permutations are admissible, each nonroot vertex has degree $1\bmod k$. A forward branch has size $1+\sum_v(\deg(v)-1)$, summed over its descendant vertices, hence $1\bmod k$. Conversely, if $w$ is admissible and its short gaps are $1\bmod k$, each nonroot $K$-vertex is reached along one of those branches. Induction from the leaves shows that its degree is $1\bmod k$ by the same branch-size identity. If $K$ contains the root, its branches now all have size $1\bmod k$ and come in antipodal pairs, one half of whose sizes sum to $N$. Thus its signed negative size, half its degree, is $N\bmod k=0$. This proves the local criterion.

# Comparable prefixes and enumeration

If $u\le_B v$ are in $P$, their ordinary noncrossing cycle partitions refine each other. Work in the support of each cycle of $v$. For a positive signed cycle, choose one of its two ordinary blocks. Its unique outside gap is greater than $N$, as above, so its support fits in an arc of length less than $N$ with consecutive spacings $1\bmod k$. The cycles of $u$ inside this block have sizes $1\bmod k$, and all their nonwrapping compressed spacings are $1\bmod k$. The type-A local criterion (Mühle, Nadeau, and Williams 2020, Theorem 1.1(iii)$\Rightarrow$(ii)) implies the same admissible sizes for the quotient on this block. For a negative block of signed size $L$, compress its antipodal support in circular order. Every original spacing is $1\bmod k$ and a gap in the compressed support is at most $L$ exactly when the original gap is at most $N$, since half-turns correspond. Hence the short-gap criterion transfers verbatim, and the signed local quotient is admissible. Thus $u^{-1}v$ is admissible. Conversely any length-additive factorization of $c$ into admissible factors may be refined factor by factor into the orbit. It gives a chain of prefixes in $P$.

For a weak $q$-element multichain the corresponding factorization has $d=q+1$ factors, including possible identities. Fix normalized rank jumps $r_1+\cdots+r_d=n$, which are their $\ell_B$-lengths divided by $k$. We count projected factorizations with one marked negative cycle via the unique lift. The ordinary mixed cycle-profile count (Goulden and Jackson 1992; Krattenthaler and Müller 2010) is $$N^{d-1}\prod_i\frac{(s_i-1)!}{\prod_a a_{i,a}!},$$ where $s_i$ is the total cycle count and $a_{i,a}$ counts cycles of length $a$, fixed points included. If a cycle is marked, its factorial is replaced by the factorial for the remaining unmarked cycles. The total projected rank is $N-1$, with the standard correction to the printed rank condition as in (Krattenthaler and Müller 2010, Theorem 5).

Let $F=1+xF^{1-k}$ and $b_r=[x^r]F^N=\frac{N}{N-(k-1)r}\binom{N-(k-1)r}{r}$ for $0\le r\le n$, by Lagrange inversion. A positive-only factor with jump $r<n$ has $s=N-kr$ cycles of lengths $1+ka$ with total $a$-sum $r$; its summed weight is $s^{-1}[x^r](1-x)^{-s}=b_r/N$. A factor containing the marked negative cycle has $s'=N-kr$ unmarked positive cycles and a marked length $ka$, $a\ge1$. Its summed weight is $$[x^r]\frac{x}{(1-x)^{1+s'}}=\binom{N-(k-1)r-1}{r-1}=\frac rN b_r.$$ This includes $r=n$, and the marked term at $r=0$ is zero. Multiplying the factor weights and summing the marked position gives $\frac1k\prod_i b_{r_i}$. Consequently the full count is $$\frac1k[x^n]F^{dN}
   =d\binom{(d-1)N+n-1}{n-1}
   =(q+1)\binom{knq+n-1}{n-1}.$$

# Scope

Krattenthaler and Müller (Krattenthaler and Müller 2010, Theorem 7) already count full-rank type-B decomposition numbers. The orbit identification and the inherited-order closure are essential here; neither general decomposition numbers nor ordinary type-A results are claimed as new. The note makes no shellability claim.

# AI Usage

OpenAI Dot located the exact type-B conjectures, developed the signed-lift and incidence-tree proof, derived the chain count and rank refinement, and tested small cases as consistency checks. The proof does not require those tests.

# AI Reviewers

A separate OpenAI review independently checked the signed gauge lift, fixed-product Hurwitz argument, rooted gap criterion, inherited-order closure, and exact cycle-profile and Lagrange enumerations.





Bessis, David. 2003. “The Dual Braid Monoid.” *Annales Scientifiques de l’École Normale Supérieure* 36: 647–83. <https://arxiv.org/abs/math/0101158>.





Goulden, Ian P., and David M. Jackson. 1992. “The Combinatorial Relationship Between Trees, Cacti and Certain Connection Coefficients for the Symmetric Group.” *European Journal of Combinatorics* 13: 357–65.





Krattenthaler, Christian, and Thomas W. Müller. 2010. “Decomposition Numbers for Finite Coxeter Groups and Generalised Non-Crossing Partitions.” *Transactions of the American Mathematical Society* 362: 2723–62. <https://arxiv.org/abs/0704.0199>.





Lando, Sergei K., and Alexander K. Zvonkin. 2004. *Graphs on Surfaces and Their Applications*. Springer.





Liu, Fu, and Brian Osserman. 2008. “The Irreducibility of Certain Pure-Cycle Hurwitz Spaces.” *American Journal of Mathematics* 130: 1687–1708. <https://arxiv.org/abs/math/0609118>.





Mühle, Henri, Philippe Nadeau, and Nathan Williams. 2019. “$k$-Indivisible Noncrossing Partitions.” <https://arxiv.org/abs/1904.05573v1>.





———. 2020. “$k$-Indivisible Noncrossing Partitions.” *Séminaire Lotharingien de Combinatoire* 81: B81d. <https://www.mat.univie.ac.at/~slc/wpapers/s81muenawi.pdf>.




