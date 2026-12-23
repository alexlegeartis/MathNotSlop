# The two questions

In their 2006 conference abstract *Some order-theoretic properties of the Motzkin and Schröder families*, §1, p. 2, Bernini and Ferrari ask

> **Open problem 1.** Describe the poset $S_n(123)$.  
> **Open problem 2.** Fixed $k\in\mathbb N,\ k>3$, for which $\tau\in S_k$ is $S_n(\tau)$ a (distributive) lattice?

The second question also requests alternative descriptions in positive cases (Bernini and Ferrari 2006); $S_n(\tau)$ is ordered by restriction of *strong* Bruhat order. Bernini’s 2006 thesis repeats both, printing $S_k(\tau)$ in the second (Bernini 2006, 96). Our answer holds for each $n\ge k\ge4$. The antecedent result of Barcucci, Bernini, Ferrari and Poneti (Barcucci et al. 2005) treats $312$ and its symmetries.

# Two walks and the order

Reversal is an order anti-isomorphism from $S_n(123)$ to $S_n(321)$, so we describe the latter. For $w\in S_n(321)$, let $I=\{i:w(i)>i\}$ and $J=w(I)$, increasingly listed as $i_r,j_r$; write $\bar i_r,\bar j_r$ for the complementary lists. The subsequences on $I$ and $I^c$ are increasing. An inversion at two excedances $i<j$ uses two values above $j$, leaving a value at most $j$ after them to form $321$. An inversion on two nonexcedances $i<j$ leaves $w(j)<w(i)\le i$ outside the first $i$ entries, so there is a value above $i$ before $i$, again forming $321$. Two increasing subsequences conversely exclude $321$. Thus $w(i_r)=j_r$ and $w(\bar i_r)=\bar j_r$. Any lists with $i_r<j_r$ are allowed, since their complementary lists satisfy $\bar j_r\le\bar i_r$ by the prefix counts. This standard encoding is not the new part; compare (Bergeron and Gagnon 2024, sec. 4).

Let $A_p=|I\cap[p]|$, $B_q=|J\cap[q]|$, for $0\le p,q\le n$. The allowed walk pairs are exactly those with increments in $\{0,1\}$, $A_0=B_0=0$, $A_n=B_n$, and $B_j\le A_{j-1}$ for $1\le j\le n$. Set $$d_{pq}=(p-q)_+,\qquad F^w_{pq}=(A_p-B_q-d_{pq})_+ .$$ The usual strong Bruhat rank criterion compares $\#\{i\le p:w(i)>q\}$ entrywise. This rank count equals $d_{pq}+F^w_{pq}$: for $p\le q$, count the matched excedances as $(A_p-B_q)_+$; for $p\ge q$, subtract $p-q$ and count the matched nonexcedances with $i>p,w(i)\le q$, giving $(q-B_q-p+A_p)_+$. Hence $u\le v$ iff $F^u\le F^v$ entrywise.

For a linear-time test, in every row with $A^u_p>B^u_p$ set $$L_p=\bar j^{\,u}_{p-A^u_p+1},\qquad R_p=j^{\,u}_{A^u_p}-1.$$ The strictly positive columns of $F^u$ are exactly $[L_p,R_p]$ in those rows and none elsewhere. For $q\le p$ this is the condition $q-B^u_q>p-A^u_p$, and for $q\ge p$ it is $A^u_p>B^u_q$. The order test is therefore $$A^v_p-A^u_p\ \ge\ \max_{L_p\le q\le R_p}(B^v_q-B^u_q)$$ on the nonempty rows. Both endpoints are nondecreasing through those rows. A monotone deque computes the maxima in linear time: append columns up to each new right endpoint, discard smaller or equal values at the tail, and remove expired columns at the head.

# An exact Hasse rule

For $u<v$, form a directed weighted graph $G$ on $a_p,b_q$, $0\le p,q\le n$. An edge $x\to y$ with weight $c$ encodes the potential constraint $Y-X\le c$. Include all the walk constraints above, with $a_0=b_0$ and normalization at $a_0$ (the constraints themselves use only differences). In each cell add $b_q\to a_p$ of weight $d_{pq}+F^v_{pq}$. If $F^u_{pq}>0$, add $a_p\to b_q$ of weight $-d_{pq}-F^u_{pq}$. Normalized integer potentials are precisely the walk pairs in $[u,v]$: the lower constraint is vacuous where the lower rank excess is zero. These potential sets are closed under coordinatewise minima and maxima, so they also describe a distributive lattice on the interval elements under the *different*, coordinatewise order.

Let $D$ be the shortest-path distances in $G$. Write $$\Delta=\{(p,q):F^u_{pq}<F^v_{pq}\},\quad
 E_{pq}=d_{pq}+F^u_{pq}+1,\quad H_{pq}=d_{pq}+F^v_{pq}-1.$$ Then $v$ covers $u$ precisely when, for all $(p,q),(r,s)\in\Delta$, $$D(b_q,b_s)+D(a_r,a_p)+H_{rs}-E_{pq}<0. \label{eq:cover}$$ Indeed, an interior element has at least one cell strictly above the lower endpoint and one cell strictly below the upper endpoint. For the selected cells this means adding $a_p\to b_q$ of weight $-E_{pq}$ and $b_s\to a_r$ of weight $H_{rs}$. Either edge alone is feasible, witnessed by $v$ or $u$. Both are feasible exactly when no new negative cycle exists; without a negative cycle, integral shortest distances from $a_0$ supply the required potentials. Every new simple negative cycle uses both edges. The left side of <a href="#eq:cover" data-reference-type="eqref" data-reference="eq:cover">[eq:cover]</a> is the weight of the closed walk using those two edges and the two original shortest paths. A negative value forces a negative cycle, and a new simple negative cycle forces that value negative. This proves <a href="#eq:cover" data-reference-type="eqref" data-reference="eq:cover">[eq:cover]</a>. After one cubic shortest-path computation, test <a href="#eq:cover" data-reference-type="eqref" data-reference="eq:cover">[eq:cover]</a> in cubic time: for each fixed $(p,s)$, independently maximize $D(b_q,b_s)-E_{pq}$ over eligible $q$ and $D(a_r,a_p)+H_{rs}$ over eligible $r$. No enumeration of the Catalan-size interval is required.

# Extrema and long covers

The identity is the least element of $S_n(321)$. For $n\ge2$ the maximal elements are exactly $$v_k=(n-k+1,\ldots,n,1,\ldots,n-k),\quad 1\le k<n .$$ In fact any avoider with $k$ excedances satisfies $A_p\le\min(p,k)=A^{v_k}_p$ and $B_q\ge(q+k-n)_+=B^{v_k}_q$. Thus it lies below $v_k$; the case $k=0$ is the identity. For $k<l$, $v_k$ has a larger first entry than $v_l$, but its first $k+1$ entries have minimum 1, unlike $v_l$. These prefix tests make them incomparable.

Put $m=n-3$, $a=m+1,b=m+2,c=m+3$, for $n\ge5$. The two 321-avoiders $$u=(a,1,c,2,\ldots,m,b),\qquad v=(a,b,c,1,\ldots,m)$$ form a cover $u\prec v$ in the induced order. To see $u<v$, compare sorted prefixes: between sizes 3 and $n-1$ the only exchange replaces $b$ by $p-2$ in the lower prefix; the first two and final prefixes are immediate. Any intermediate must start with $a$ and have $c$ in position 3, since the upper prefix of length 2 has maximum $b$ and the lower prefix of length 3 has maximum $c$. If the second entry is $b$, the suffix must increase to avoid a 321 starting with $c$, so the permutation is $v$. Otherwise the second entry is at most $m$, and must be 1 since $a,w(2),1$ would otherwise be a 321. The increasing suffix then gives $u$. Their inversion numbers are $2m$ and $3m$. Each avoider has a saturated chain from the identity of length equal to its inversion number: swapping an adjacent inverted pair removes only that value inversion and cannot create a 321. Thus $[\mathrm{id},v]$ has saturated chains of lengths $3m$ and $2m+1$, and no rank function.

# Longer single patterns



**Theorem 1**. *For all $n\ge k\ge4$ and $\tau\in S_k$, the induced strong Bruhat order on $S_n(\tau)$ is not a lattice.*





*Proof.* The two simple reflections $s_1,s_2$ lie below both $s_1s_2,s_2s_1$ by the subword criterion. A common upper bound below both rank-two elements cannot exist, so an induced subset containing these four lacks a join. For $\operatorname{inv}(\tau)\ge3$, all four avoid $\tau$ by their inversion counts. For $\operatorname{inv}(\tau)\le2$, left multiplication by the longest element gives the dual four-element obstruction to a meet. All four dual permutations have at most two noninversions, while $\tau$ has at least $\binom{k}{2}-2\ge4$ noninversions, so all are avoiders. ◻



# Related work

Bergeron and Gagnon (Bergeron and Gagnon 2024) give an existential quotient order on excedance classes, whose minima are 321-avoiders. The order on the minima themselves is different: already for $n=3$ it has two maximal elements, unlike the quotient lattice. Mazorchuk and Steinberg (Mazorchuk and Steinberg 2012) study Catalan quotient fibers and double-Catalan representatives, also a distinct order problem. Our cover test concerns the induced order, not the covers of the full Bruhat order or the quotient.

# AI Usage

OpenAI Dot selected and compared the original questions, developed the walk rank formula, shortest-path cover criterion and constructions, checked small cases with exact integer computation, and drafted the note. The proofs do not depend on that computation.

# AI Reviewers

An independent OpenAI Dot reviewer checked the exact problem statements and independently verified the walk/rank correspondence, graph interval and cover criterion, the long cover and inversion counts, and the four-element lattice obstruction.





Barcucci, Elena, Antonio Bernini, Luca Ferrari, and Maddalena Poneti. 2005. “A Distributive Lattice Structure Connecting Dyck Paths, Noncrossing Partitions and 312-Avoiding Permutations.” *Order* 22: 311–28. <https://doi.org/10.1007/s11083-005-9021-x>.





Bergeron, Nantel, and Lucas Gagnon. 2024. “The Excedance Quotient of the Bruhat Order, Quasisymmetric Varieties, and Temperley–Lieb Algebras.” *Journal of the London Mathematical Society*. <https://doi.org/10.1112/jlms.13007>.





Bernini, Antonio. 2006. “Some Properties of Pattern Avoiding Permutations.” PhD thesis, Università degli Studi di Firenze. <https://jl.baril.u-bourgogne.fr/Bernini.pdf>.





Bernini, Antonio, and Luca Ferrari. 2006. “Some Order-Theoretic Properties of the Motzkin and Schröder Families.” Extended abstract, Permutation Patterns 2006, Reykjavík. <https://citeseerx.ist.psu.edu/document?doi=dd82d0a95198f4c40a290f54cfcdffdbd24a2ade&repid=rep1&type=pdf>.





Mazorchuk, Volodymyr, and Benjamin Steinberg. 2012. “Double Catalan Monoids.” *Journal of Algebraic Combinatorics* 36: 333–54. <https://doi.org/10.1007/s10801-011-0336-y>.




