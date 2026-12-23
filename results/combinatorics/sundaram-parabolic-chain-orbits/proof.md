# Original questions

For a Weyl group $W$ and a subgroup $H$, write $K(W,H)$ for the number of $H$-orbits of maximal chains in the intersection lattice of $W$. Write $T(W)$ for the size of its largest descent class. The partition lattice exhibits the identities $K(S_n,S_n)=E_{n-1}$ and $K(S_n,S_{n-1})=T(S_n)=E_n$, where $E_n$ is the Euler number (Sundaram 2016, sec. 2). Sundaram asks whether this phenomenon generalizes to types B and D and asks for the orbit counts under parabolic subgroups, specifically mentioning $B_{n-1}$ acting in type B (Sundaram 2016, Question 2.7, p. 6 of the preprint). Separately, for the identity in her Proposition 2.8, she asks:

> Is there a natural topological explanation, again in terms of quotient complexes, for the recurrence of Proposition 2.8? *Sundaram, Question 2.9, p. 6 of the 2015 preprint (Sundaram 2016).*

# Coordinate-fixing parabolics

Let $W_B(n)$ be the signed permutation group and let $W_D(n)$ be the subgroup with even sign parity. The parabolics $W_B(n-1)$ and $W_D(n-1)$ fix the last coordinate vector and act on the intersection lattice in rank $n$. Set $E=\sec x+\tan x$ and $B=(1-\sin x)^{-1}=E'$.



**Theorem 1**. *The exponential generating functions for these two actions are $$\begin{aligned}
 \sum_{n\ge1}K(W_B(n),W_B(n-1))\frac{x^n}{n!}
   &=B(E-1),\\
 \sum_{n\ge2}K(W_D(n),W_D(n-1))\frac{x^n}{n!}
   &=\sec x\big((2-x)E^2-xE-2\sin x-2\big).
\end{aligned}$$ The type-D formula uses the signed-coordinate convention also for $D_2,D_3$. In rank four the orbit counts are $45$ and $28$, while the largest descent classes have sizes $57$ and $23$, respectively.*



A flat is described by a zero block and signed nonzero blocks, with signs identified up to simultaneous reversal within each block. This follows by viewing $x_i=\pm x_j$ as edges: a consistent connected component has a free common coordinate up to signs; an inconsistent one is forced to zero. Type B also allows equations $x_i=0$. In type D the zero-block size cannot be one, and any prescribed zero block of size at least two can be forced by the equations $x_i=x_j$ and $x_i=-x_j$ on two of its coordinates and equalities linking the rest. The rank is $n$ minus the number of nonzero blocks.

A coatom is a line with one nonzero block of size $k$ and zero block of size $\ell=n-k$. Flats containing that line split as the product of the arrangement on the zero block and the ordinary partition lattice on the $k$ nonzero coordinates, after correcting signs. Indeed, the hyperplanes containing the line are precisely the two corresponding groups of equations. As in Josuat-Vergès’s full-group enumeration (Josuat-Vergès 2015, Proposition 3.2 and Sections 4.2–4.3), split maximal chains by the orbit of this coatom. For each representative, use its setwise stabilizer on the factor interval. When its action on the two factors has product image, the number of chain orbits is the product of the factor orbit counts times $\binom{n-1}{k-1}$. The factor step word records the interleaving and is unaffected by the stabilizer.

Here are the series used below. The unmarked type B series is $B$. In the type D lattice let $J$ count unmarked chain orbits under the ambient signed group and $D$ under the even-signed group. Josuat-Vergès gives, with the forbidden linear term removed and constant term kept at one, $$J=B(2-\cos x-x),\qquad D=J+\sec x-1 .$$ The ordinary partition-lattice series on a $k$-block has coefficients $E_{k-1}$ for the whole symmetric group and $E_k$ for its point stabilizer (Sundaram 2016, sec. 2).

For type B, let $A$ be the sought series with the coordinate mark fixed. For each $(k,\ell)$ and prescribed side of the mark, there is one line orbit. With the mark in the zero block, the two factors have marked type B and ordinary unmarked actions. With the mark in the nonzero block, they have unmarked type B and ordinary marked actions. For the exponential series, the interleaving factors give $A'=EA+BE'$ with $A(0)=0$. Since $B'=EB$, this gives $A=B(E-1)$.

For the type D lattice, denote the marked series for the ambient signed subgroup and the even-signed subgroup by $U$ and $V$, both with zero constant and linear terms. Under the marked signed subgroup the two mark locations again give one orbit each, with product actions. Hence $U'=EU+E'J-1$, subtracting the formal rank-one term. For the marked even-signed subgroup:

- If the mark is in the zero block, at least one other zero coordinate is available to correct the parity of a line representative, so there is one orbit. In the stabilizer a simultaneous sign flip on the nonzero block compensates an odd number of zero-block sign flips exactly when $k$ is odd. This global flip acts trivially on the nonzero partition factor. Thus the product action uses the marked even-signed group when $k$ is even and the marked signed group when $k$ is odd. The contribution is $V\tan x+U\sec x$.

- If the mark is in the nonzero block, normalize the marked coordinate positive. The stabilizer cannot flip the global line sign, so it acts by the even-signed group on the zero block and the point stabilizer on the nonzero block. When the zero block is nonempty, it can correct the parity of any line sign pattern and there is one orbit. When it is empty there are two orbits, distinguished by sign parity in the normalized vector, with the same factor action. This contributes $E'(D+1)$.

Thus $V'=\tan x\,V+\sec x\,U+E'(D+1)-2$, the last subtraction again removing the formal rank-one coefficient. Use $E'=B$, $E\cos x=1+\sin x$, and $E^2=2B-1$. Integration, or direct substitution, yields $$U=B\big((2-x)E-x-\cos x-1\big),\quad
 V\cos x=(2-x)E^2-xE-2\sin x-2.$$ The first four coefficients of $A$ at ranks $2$ through $5$ are $3,11,45,211$, and the corresponding ones for $V$ are $2,7,28,127$.

For the descent-class comparison, one may use $\#\{\operatorname{Des}(w)\subseteq I\}=|W|/|W_{S\setminus I}|$ and inclusion-exclusion, where $S$ is the simple system. Equivalently, enumerate signed windows of length four; index $0$ is a descent for $w_1<0$ in B and $w_1+w_2<0$ in D, and index $i=1,2,3$ for $w_i>w_{i+1}$. The first eight entries of the class-size lists, indexing subsets by their bit masks, are $$\begin{aligned}
 B_4 &: (1,15,31,17,23,57,41,7),\\
 D_4 &: (1,7,7,17,23,17,17,7).
\end{aligned}$$ The last eight entries are the first eight in reverse order, by multiplication by the longest element. This verifies both maxima and the failure of the proposed coincidence.

# An exact formula for any parabolic

A parabolic $H$ is the stabilizer of a generic point in its fixed flat. A signed-coordinate relabeling can make that point nonnegative; even an odd relabeling is an automorphism of the type D lattice. If there are $z$ zero coordinates and positive equal-value blocks of sizes $a_1,\ldots,a_s$, then $$H=G_z\times\prod_{i=1}^s S_{a_i},
 \qquad G_z=W_B(z)\ \text{or}\ W_D(z),$$ with the empty factor trivial.

For a signed permutation $u$, list the signed partitions fixed by $u$ at each rank. Build the $0$–$1$ matrix $M_r(u)$ between its fixed flats of ranks $r$ and $r+1$, putting a one for geometric containment of the second flat in the first. This is a finite entrywise test: encode a flat by $f_i=0$ on the zero block and by a signed block index otherwise. The flat $g$ is contained in $f$ precisely if $g_i=0$ when $f_i=0$, and whenever $|f_i|=|f_j|>0$ the two values $\operatorname{sgn}(f_i)g_i$ and $\operatorname{sgn}(f_j)g_j$ are equal. The scalar $$c(u)=M_0(u)M_1(u)\cdots M_{n-1}(u)$$ counts the maximal chains fixed by $u$, because ranks prevent a fixed chain from permuting its flats.

Use one representative $u$ per combination of cycle types in $H$ and sum $c(u)$ with the following product weights. For an ordinary block the cycle multiplicities $m_j$ give weight $\prod_j(j^{m_j}m_j!)^{-1}$. In the zero block positive and negative cycle multiplicities $m_j^+,m_j^-$ give weight $$\prod_j\big((2j)^{m_j^++m_j^-}m_j^+!m_j^-!\big)^{-1}.$$ For a nonempty $W_D(z)$ block restrict to even $\sum_jm_j^-$ and double that weight. A uniform signed permutation has independent fair products of signs on its cycles, which explains this cycle index and the parity restriction. The representative count $c(u)$ is invariant under ambient signed conjugation, so there is no need to split cycle classes in type D. Burnside’s lemma proves the formula. Thus the calculation passes through fixed-flat incidence matrices and integer partitions, without listing maximal chains. Only the distinguished parabolics above have been given closed trigonometric series here.

# The quotient cone for the known recurrence

For $S\subseteq\{1,\ldots,n-2\}$ not containing 1, write $X=\Delta(\Pi_n(S))$ and $Y=\Delta(\Pi_n(S\cup\{1\}))$. Let $a$ be a fixed atom and $L=\Delta((a,\hat 1)_S)$ its upper link. Write $G=S_n$ and $G_a$ for the atom stabilizer. The actual quotient is the pushout $$Y/G\ \cong\ (X/G)\ \cup_{\,L/G_a}\ \operatorname{Cone}(L/G_a),$$ along the map induced by inclusion $L\to X$. Indeed, a simplex outside $X$ contains one atom. The symmetric group is transitive on atoms, and two cone points with positive apex coordinate at $a$ are equivalent exactly under $G_a$. Points on the base map into $X/G$. This proves the claimed identifications and the homeomorphism by compactness. The attaching map need not be injective.

The link identifies with $\Delta(\Pi_{n-1}(S-1))$ after treating the two-element block of $a$ as one marked point. The stabilizer acts by $S_{n-2}$ on the other points. Put $d=|S|>0$. Rank selection in the partition lattice is Cohen–Macaulay, so $X,L$ have reduced rational homology concentrated at $d-1$ and $Y$ at $d$. This concentration passes to the quotients: the cellular chains of each quotient are the coinvariants of the simplicial chains, since ranks force the stabilizer of a simplex to fix it pointwise. Over $\mathbb Q$, coinvariants are exact and have the same dimension as invariants. The reduced mapping-cone sequence therefore yields $$0\longrightarrow\widetilde H_d(Y/G)
 \longrightarrow\widetilde H_{d-1}(L/G_a)
 \longrightarrow\widetilde H_{d-1}(X/G)
 \longrightarrow0 .$$ Taking dimensions gives the known identity $b_{S\cup\{1\}}(n)+b_S(n)=b'_{S-1}(n-1)$. For $S=\varnothing$, it reads $0+1=1$ with augmented homology.

# Related work and scope

The unmarked enumeration and coatom method are due to Josuat-Vergès (Josuat-Vergès 2015). Springer (Springer 1971) studied largest descent classes, a different invariant outside the original type-A coincidence. Sundaram’s antichain removal and plethystic identity (Sundaram 1994, 2016) and the quotient partitionings of Hanlon and Hersh (Hanlon and Hersh 2003) are antecedents of the topological argument. The contribution there is the quotient attaching map explaining a known recurrence.

# AI Usage

OpenAI Dot developed the parity-sensitive marked coatom recurrences, the fixed-flat cycle-index formula and the quotient mapping-cone argument, and drafted the note. Small-rank chain counts were also checked by independently enumerating fixed flats and applying Burnside’s lemma.

# AI Reviewers

An independent review in the parent Dot thread verified the original scope, the sign parity and stabilizer cases, both generating functions, the arbitrary-parabolic transfer, and the quotient attaching map and rational homology sequence.





Hanlon, Phil, and Patricia Hersh. 2003. “Multiplicity of the Trivial Representation in Rank-Selected Homology of the Partition Lattice.” *Journal of Algebra*. <https://doi.org/10.1016/S0021-8693(03)00372-7>.





Josuat-Vergès, Matthieu. 2015. “A Generalization of Euler Numbers to Finite Coxeter Groups.” *Annals of Combinatorics* 19 (2): 325–36. <https://doi.org/10.1007/s00026-015-0267-8>.





Springer, T. A. 1971. “Remarks on a Combinatorial Problem.” *Nieuw Archief Voor Wiskunde* 19 (3): 30–36.





Sundaram, Sheila. 1994. “The Homology Representations of the Symmetric Group on Cohen–Macaulay Subposets of the Partition Lattice.” *Advances in Mathematics* 104 (2): 225–96.





———. 2016. “Some Problems Arising from Partition Poset Homology.” In *The Mathematical Legacy of Richard p. Stanley*, edited by Patricia Hersh, Thomas Lam, Pavlo Pylyavskyy, and Victor Reiner, 100:335–52. Miscellaneous Books. American Mathematical Society. <https://doi.org/10.1090/mbk/100/20>.




