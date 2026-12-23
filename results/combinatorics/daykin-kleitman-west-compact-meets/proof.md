# Original question

For subsets $A,B$ of a finite lattice write $A\wedge B=\{a\wedge b:a\in A,\ b\in B\}$. Following (Daykin, Kleitman, and West 1979, 138), call a set compact if it contains every lattice point between two of its members. The authors asked whether, for fixed $|A|$ and $|B|$, $|A\wedge B|$ is minimized by some pair of compact sets, and explicitly asked whether this holds at least in distributive lattices. West reiterated the distributive conjecture in (West 1982, sec. 5). Compact means order-convex, not an order ideal.

# Seven elements suffice

Let $L$ be the lattice of order ideals of the ordinal sum of two two-element antichains. Its elements have order $$0<a,b<m<c,d<1,$$ with precisely $a,b$ and $c,d$ incomparable. The meet operation is intersection of order ideals, so $L$ is distributive. Take $$A=\{0,a,m,c\},\qquad B=\{0,a,m,d\}.$$ Then $A\wedge B=\{0,a,m\}$.

Every compact four-set contains $m$: neither strict side of $m$ has four points, and any set straddling $m$ must contain it. If one of two compact four-sets contains $1$, every point of the other set occurs as a meet. If one contains $0$, it contains the whole lower diamond, whose four points occur as meets with the $m$ of the other set. In either case there are at least four meets.

Otherwise both sets are contained in $\{a,b,m,c,d\}$. The meet family contains $m$ and every lower atom used by either set, by meeting with $m$ in the opposite set. If only one lower atom is used, both sets contain both $c,d$, giving at least four meets. If two lower atoms are used, any shared upper coatom gives the fourth meet. If there is no shared one, each of the two sets uses one coatom and both lower atoms. Their meet $a\wedge b=0$ gives the fourth. The compact minimum is exactly four: take the lower diamond twice.

For the unrestricted lower bound, assume neither four-set contains $1$, since that would give four meets immediately. They are then subsets of a six-element set and share at least two elements, all of which occur as meets. If they share exactly two, their union is the full six-element set. If $0$ is not shared, it occurs as a third meet. If $0$ is shared, both sets contain a point at least $m$. If the other shared point is below $m$, the meet of two such points gives a third. If the other shared point is at least $m$, meeting it with either lower atom gives an additional meet. Thus the unrestricted minimum is three.

# Minimality among distributive lattices

By the finite distributive-lattice representation theorem, such a lattice is $J(P)$ for a finite poset $P$. The number of its elements equals the number of antichains of $P$, including the empty set. If $|J(P)|\le6$, then $|P|\le5$. For $|P|\ge4$ there is at most one incomparable pair, so $J(P)$ is a chain or a chain with one rank doubled into two incomparable points. For $|P|\le3$, the same possibilities and products of chains exhaust the list: the only additional posets are a three-point poset with one relation, giving $C_2\times C_3$ as its ideal lattice, and smaller antichains, giving chains or $C_2\times C_2$. A three-point antichain has eight ideals. Products of chains are covered by (Daykin, Kleitman, and West 1979, Theorem 2).

In a chain with one doubled rank $\{a,b\}$, put $z=a\wedge b$ and prescribe positive sizes $r\le s$. If a member of one family dominates the entire other family, at least $r$ distinct meets result. The only possible exception is when both families’ highest rank is the doubled rank. If a point of that rank is shared and one family uses only that point at that rank, its whole family is realized as meets. If both families use both points, their whole union is realized as meets. Otherwise they choose opposite singletons at the doubled rank. The meet family is then the union of their parts below that rank together with $z$, with size at least $s-1$. Thus an improvement on $r$ is possible only when $r=s\ge2$ and there are at least $r-1$ elements at or below $z$. In that case take the same interval of $r-1$ points ending at $z$, and add $a$ to one set and $b$ to the other. These compact sets attain $r-1$. Otherwise $r$ is attained by nested order ideals of the prescribed sizes, using initial segments of a linear extension. Empty sizes are immediate. No distributive lattice with fewer than seven elements is a counterexample.

# The additive gap is unbounded

For $q\ge1$, glue the top of a lower Boolean lattice $B_{2q+1}$ to the bottom of an upper $B_{2q}$, at the shared point $m$. This is again distributive, realized as the ideal lattice of the ordinal sum of the two defining antichains. Let $N=2^{2q+1}$, the size of the lower lattice, and prescribe both family sizes $N$.

Every compact $N$-set contains $m$, since neither strict side has $N$ elements. Its intersection with the lower lattice is an order filter of size greater than $N/2$, because the upper strict side has $N/2-1$ elements. If $F,G$ are the two lower filters, there is an $S\in F$ with Boolean complement $S^{\mathrm c}\in G$ by their sizes. Every lower $T$ then occurs as the meet of $S\cup T\in F$ and $S^{\mathrm c}\cup T\in G$. The compact minimum is $N$, attained by taking the whole lower lattice twice.

Split the upper coordinates into two $q$-sets and let $U,V$ be the two full subcubes on the respective coordinates, both based at $m$. They meet across only at $m$. Take a lower order ideal of size $N-2^q$ and adjoin $m$, forming a meet-closed set $C$. The families $C\cup U,C\cup V$ have size $N$ and meet family exactly $C$, of size $N-2^q+1$. This gives an additive gap at least $2^q-1$, without claiming the unrestricted minimum in this larger example.

#### Related work.

The five-element example in (Daykin, Kleitman, and West 1979, 138) excludes minimization by order ideals, but still has a compact minimizing pair. The products-of-chains theorem in that paper is not contradicted by the lattice above.

#### AI Usage.

OpenAI Dot screened finite distributive lattices for a witness and developed the analytic count, compactness obstruction and minimality argument. The proof does not depend on the search.

#### AI Reviewers.

A separate OpenAI agent independently checked the original scope, the exact three-versus-four count, the classification of the smaller distributive lattices, and the unbounded-gap construction.





Daykin, D. E., D. J. Kleitman, and D. B. West. 1979. “The Number of Meets Between Two Subsets of a Lattice.” *Journal of Combinatorial Theory, Series A* 26 (2): 135–56. <https://doi.org/10.1016/0097-3165(79)90063-3>.





West, Douglas B. 1982. “Extremal Problems in Partially Ordered Sets.” In *Ordered Sets*, 473–521. Springer. <https://doi.org/10.1007/978-94-009-7798-3_16>.




