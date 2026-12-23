# The conjecture

Conjecture 1.2 of (Gerbner et al. 2012), posed in their [April 2010 manuscript, p. 2](https://users.renyi.hu/~gerbner/papers/glpps2.pdf#page=2) and repeated in the [December 2010 manuscript, p. 3](https://www.renyi.hu/~patkos/almostint12.pdf#page=3), asks whether, for each fixed integer $\ell\ge2$ and all sufficiently large $n$, a family $\mathcal F\subseteq 2^{[n]}$ with $$\bigl|\{B\in\mathcal F:A\cap B=\varnothing\}\bigr|\le\ell
\quad(A\in\mathcal F)$$ must satisfy $|\mathcal F|\le b_n$, where $$b_{2k}=2^{2k-1}+\tfrac12\binom{2k}k,\qquad
b_{2k+1}=2^{2k}+\binom{2k}k.$$ For even $n$ the proposed unique extremizer consists of all sets of size at least $n/2$; for odd $n$ it consists of all sets of size greater than $n/2$ and the $\lfloor n/2\rfloor$-sets omitting a fixed point. The authors prove the case $\ell=2$ in Theorem 5.5 of the December manuscript.



**Theorem 1**. *Write $M(n,\ell)$ for the true maximum. For $\ell\ge3$, put $s=\ell-2$. Then for $k\ge s$, $$M(2k+1,\ell)-b_{2k+1}\ \ge\
\sum_{j=1}^{s}
 \frac{\binom{2j-1}{j-1}\binom{2k-2j}{k-j}}{k-j+1}.$$ For $\ell\ge4$ and $k\ge2$, $$M(2k,\ell)-b_{2k}\ \ge\ \frac{\binom{2k}{k}}{2(2k-1)}.$$ For each fixed $\ell$ and each parity in the corresponding range, the excess is $\Theta_\ell\!\bigl(\binom n{\lfloor n/2\rfloor}/n\bigr)$ as $n\to\infty$.*



# The constructions

#### Odd ground sets.

Let $n=2k+1$. Mark a block $T$ of $2s+1$ points. Include all sets of size at least $k+1$, and precisely the $k$-sets $A$ with $|A\cap T|\le s$. Each larger set has at most one disjoint member, and each selected $k$-set has exactly one larger disjoint member, its complement. For two disjoint selected $k$-sets with $p$ and $q$ marked points, their $2k-p-q$ unmarked points must fit into $2k-2s$ unmarked points. Therefore $p=q=s$. A selected $k$-set with $s$ marked points then has exactly $s+1$ disjoint $k$-sets: the unmarked part is forced and the marked part can be any $s$ of the remaining $s+1$ marks. The required maximum number of disjoint members is $s+2=\ell$.

Let $a_j$ count the selected $k$-sets for a block of $2j+1$ marks and threshold $j$; in particular $a_0=\binom{2k}k$. When two marks are added and the threshold increases from $j-1$ to $j$, the gained sets have $j$ old marks and no new ones, and the lost sets have $j-1$ old marks and both new ones. Thus $$a_j-a_{j-1}
=\binom{2j-1}{j-1}\left[\binom{2k-2j}{k-j}-\binom{2k-2j}{k-j-1}\right]
=\frac{\binom{2j-1}{j-1}\binom{2k-2j}{k-j}}{k-j+1}.$$ Here a binomial coefficient with negative lower index is zero. This proves the first bound by summing. Already $j=1$ contributes $\binom{2k-2}{k-1}/k$, a fixed positive multiple, asymptotically, of $\binom{2k+1}{k}/(2k+1)$.

#### Even ground sets.

Let $n=2k$ and mark two points. Include all sets of size at least $k+1$, all $k$-sets not containing both marks, and all $(k-1)$-sets avoiding both. Every member has at least $k-1$ unmarked points, and the unmarked ground set has size $2k-2$. A member with strictly more than $k-1$ unmarked points has no disjoint member. Otherwise a disjoint member must have the complementary unmarked $(k-1)$-set and can use any of the four subsets of the marked pair. Thus there are at most four disjoint members. We add $\binom{2k-2}{k-1}$ sets to, and remove $\binom{2k-2}{k-2}$ sets from, the original construction. Their difference is the second bound. Equivalently, this family is the old odd $\ell=2$ extremizer with an extra unrestricted coordinate.

#### Matching order of the excess.

A family of bounded disjointness is $(1,\ell+1)$-union-intersecting: a set in it cannot be disjoint from the union of $\ell+1$ distinct other members. Katona and Nagy (Katona and Nagy 2015, Theorem 7(e), eq. (30)) already prove $$M(n,\ell)\le 2^{n-1}+\binom n{\lfloor n/2\rfloor}
 \left(\tfrac12+\frac{\ell-1}{n}+O_\ell(n^{-2})\right).$$ In either parity $b_n\ge 2^{n-1}+\tfrac12\binom n{\lfloor n/2\rfloor}$; the two constructions prove the matching lower order in the stated ranges. The even case $\ell=3$ and the optimal constants in the excess are not asserted.

# Related work

Katona and Nagy (Katona and Nagy 2015) prove the two leading terms for this nonuniform extremal problem, taking the degree-two construction as a lower bound in their eq. (31). Gerbner and Patkós (Gerbner and Patkós 2026) discuss the same two-term estimate in the language of the Kneser cube. That estimate does not distinguish the conjectured cardinality from the constructions above. The uniform exactly-regular conjecture (Conjecture 1.1 of (Gerbner et al. 2012)) was proved by Scott and Wilmer (Scott and Wilmer 2014) and is a separate result.

# AI Usage

OpenAI Dot located the exact question, devised the marked-block construction and even lift, derived the binomial counts, and compared them with the published upper bound.

# AI Reviewers

An independent OpenAI Dot review checked both degree calculations, the two-mark increment identity, the parity scope, and the comparison with the original conjecture and prior upper bound. No formal proof assistant was used.





Gerbner, Dániel, Nathan Lemons, Cory Palmer, Balázs Patkós, and Vajk Szécsi. 2012. “Almost Intersecting Families of Sets.” *SIAM Journal on Discrete Mathematics* 26 (4): 1657–69. <https://doi.org/10.1137/120878744>.





Gerbner, Dániel, and Balázs Patkós. 2026. “A Note on Vertex Turán Problems in the Kneser Cube.” *Graphs and Combinatorics*. <https://doi.org/10.1007/s00373-026-03013-z>.





Katona, Gyula O. H., and Dániel T. Nagy. 2015. “Union-Intersecting Set Systems.” *Graphs and Combinatorics* 31 (5): 1507–16. <https://doi.org/10.1007/s00373-014-1456-7>.





Scott, Alex, and Elizabeth Wilmer. 2014. “Hypergraphs of Bounded Disjointness.” *SIAM Journal on Discrete Mathematics*. <https://doi.org/10.1137/130925670>.




