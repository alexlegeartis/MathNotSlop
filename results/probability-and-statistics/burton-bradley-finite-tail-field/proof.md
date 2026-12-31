# Finite-State Tail Determinism with Independent Halfspaces (2005)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 22 December 2026; revised 31 December 2026.

## Abstract

We prove that the finite-state part of Burton's question recorded by Bradley (2005) has an affirmative answer. For every \(d\ge2\) there is a nondegenerate strictly stationary random field on \(\mathbb Z^d\), taking at most \(512\) values per site, whose opposite coordinate halfspaces are independent across one missing layer, yet whose tail determines the entire field almost surely. The construction combines critical planar percolation with parity equations and independent random seeds. The two-state strengthening is not addressed.

## The question

A field \(X=(X_z)_{z\in\mathbb Z^d}\) is *lattice-halfspace one-dependent* if, for every coordinate \(i\) and integer \(m\), the fields on the two sets 

\[
L=\{z:z_i\le m\},\qquad R=\{z:z_i\ge m+2\}
\]

are independent. It is *tail deterministic* if \(X\) has an almost-surely equal version measurable with respect to its own raw tail 

\[
\mathcal T_X=\bigcap_{F\subset\mathbb Z^d,\ |F|<\infty}
      \sigma(X_z:z\notin F).
\]

Bradley ([1994, p. 593, Proposition 1 and Theorem 1](https://doi.org/10.1090/S0002-9939-1994-1219721-3)) constructed a nonstationary binary field and a stationary real-valued field satisfying the dependence and tail conditions. For each \(d\ge2\), Burton asked whether one could take the alphabet to be finite:

> "does there exist a nondegenerate, strictly stationary, finite-state (or even 2-state) random field"
>
> [Burton's question in Bradley (2005), Question 10, p. 136.](https://arxiv.org/pdf/math/0511078v1#page=30)

Here the independence condition refers to coordinate halfspaces, not arbitrary separated sets.

**Theorem 1.** For every \(d\ge2\), there exists a nondegenerate strictly stationary random field on \(\mathbb Z^d\) with alphabet \(\{0,1\}^9\), satisfying lattice-halfspace one-dependence and tail determinism.

## Finite blocks on the triangular lattice

On \(\mathbb Z^2\) use the triangular graph with steps \(\mathcal D=\{\pm e_1,\pm e_2,\pm(e_1+e_2)\}\). This is the usual triangular lattice in a coordinate basis making an angle of \(120^\circ\). At each site \(z\), take a fair marker \(\eta_z\), a fair seed \(\xi_z\) and seven fair primitive mask bits \(U_{z,p}\) indexed by \(p\in\{0\}\cup\mathcal D\). All these bits, over all sites, are independent. The marker field is site percolation at density \(1/2\), with open sites those for which \(\eta_z=1\).

We use two consequences of the standard annular circuit estimate of Werner ([preprint §1.4, Lemma 1.2 and Corollary 1.2](https://arxiv.org/pdf/0710.0856v3#page=14)). In the disjoint dyadic hexagonal annuli, the probability of a closed circuit separating the origin from infinity is bounded below by a positive constant. The same holds for open circuits by color symmetry. The annuli are disjoint, so independence and the second Borel–Cantelli lemma give arbitrarily remote circuits of each color almost surely. Closed circuits eventually surround every fixed site, so all open clusters are finite. Open circuits eventually enclose every prescribed finite set \(F\), in the following graph sense: choose a connected inner graph ball containing \(F\); all its vertices can reach the origin without crossing the circuit, and thus belong to a finite component of its complement. The circuit vertex sets can have arbitrarily large cardinality: if their coordinate spans were bounded, they could not separate arbitrarily large inner graph balls from infinity, by the outward coordinate-ray test. A connected set of coordinate span \(s\) has at least \(s+1\) vertices, since each step changes the coordinate by at most one. These two percolation consequences will provide the checks for encoding and recovery; they say nothing about the mask bits.

For each finite open cluster \(C\), let \(N[C]\) denote its closed graph neighborhood. Give \(C\) the mask block 

\[
P(C)=\{(z,0):z\in C\}\ \cup\
       \{(y,z-y):z\in C,\ y\notin C,\ z-y\in\mathcal D\}.
\]

A boundary port at \(y\) points to the specified adjacent open destination \(z\). Thus every central or boundary port has at most one owner cluster, and different blocks are disjoint. The sites carrying \(P(C)\) are exactly \(N[C]\). A finite candidate \(C\) is certified as a full open cluster by the markers on \(N[C]\): \(C\) must be connected and open and all its outside neighbors closed. The certificate uses no further marker information.

Let \(I(C)\) be the union of the finite graph components of \(\mathbb Z^2\setminus C\), and set 

\[
J(C)=\{z\in I(C):z\notin N[C]\}.
\]

The hull \(C\cup I(C)\) is finite. Indeed, any point outside a bounding coordinate box of \(C\) has a coordinate ray to infinity avoiding \(C\), and consequently belongs to an infinite component.

We use the hull cardinality as a rank. Suppose a distinct open cluster \(D\) meets a finite complementary component \(K\) of \(C\). Then \(D\subset K\), by connectivity and disjointness from \(C\). Every vertex outside \(K\) can reach \(C\) by a graph path that never enters \(K\): stop a path to \(C\) at its first visit to \(C\); entry into the complementary component \(K\) before then is impossible from another complementary component. Within \(C\), reach a vertex of greatest first coordinate and follow the outward coordinate ray. That ray avoids \(C\) after its first vertex and lies outside \(K\), since a finite complementary component lies in the coordinate box of \(C\). Hence every vertex outside \(K\) can reach infinitely many vertices without entering \(K\), and so avoids \(D\). It follows that \(D\cup I(D)\subset K\), and the hull rank of \(D\) is strictly less than that of \(C\). Also \(N[D]\subset K\), since an edge leaving \(K\) would meet \(C\), contrary to nonadjacency of distinct open clusters. Consequently every mask port at a site of \(J(C)\) is either free or owned by a cluster of strictly smaller hull rank: its open owner site or destination lies in the same complementary component. This is the dependency order used below.

## The parity equations

Write \(q(C)=\lfloor\sqrt{|C|/9}\rfloor\) and let \(a(C)\) be the lexicographically least site of \(C\). If \(q=q(C)>0\), assign the first \(9q^2\) seeds of \(C\), in lexicographic order, to the triples 

\[
0\le r_1,r_2<q,\qquad 0\le b<9,
\]

using the index \(9(qr_1+r_2)+b\) starting from zero. For \(z\in\mathbb Z^2\) and \(0\le b<9\), let \(\kappa_C(z,b)\) be the assigned seed for the residues of \(z-a(C)\) modulo \(q\) and the bit index \(b\). If \(q=0\), use zero coefficients. These operations commute with translations: lexicographic comparison is preserved, and the residues relative to the anchor do not change.

The observed vector \(X_z\) consists of the marker, the seed and the seven output masks \(M_{z,p}\). Denote its nine bits by \(X_{z,b}\), \(0\le b<9\), with marker bit \(b=0\). For \(C\), designate the central port at \(a(C)\) as the pivot. All free and nonpivot mask ports copy their respective primitive bits. Choose the pivot output so that over \(\mathbb F_2\) 

\[
\bigoplus_{p\in P(C)}M_p=
 \bigoplus_{\substack{z\in J(C)\\0\le b<9}}
       \kappa_C(z,b)X_{z,b}.
\tag{1}
\]

The right side depends only on the fixed labels, free masks and masks owned by strictly smaller hulls. Recursion on hull rank therefore gives a unique assignment satisfying the equations and copy conditions.

This definition makes sense for arbitrary marker configurations: use only certified finite clusters, leaving every otherwise unowned port free. To see measurability, truncate the recursion at rank \(n\), using the primitive bit wherever a larger-rank pivot is reached. At any coordinate the pivot case is determined by the countably many possible finite cluster certificates. For each such certificate the right side reads finitely many lower-rank outputs. Induction gives measurability of each truncated coordinate. They stabilize at the exact output once \(n\) reaches the owner rank (free ports require no recursion), so the output is measurable.

All choices commute with lattice translations, and the primitive product law is translation invariant. Hence \(X\) is strictly stationary. The vector has nine bits; its marker is fair, proving nondegeneracy and the asserted bound of \(2^9=512\) states.

## Independent halfspaces

The crucial fact is that changing the choice of pivot in each block does not change the distribution of its output.

Fix the markers and seeds and consider two lists of pivots. First compute the outputs for the old list. For the new list, use the old output at each new nonpivot as its new primitive input; at each new pivot store the unused primitive bit of the old pivot of that block. Leave free ports unchanged. The old outputs satisfy all the parity equations and the new copy conditions. Uniqueness by rank therefore makes them exactly the outputs of the new construction on the transformed primitive inputs. Reversing the change of pivots restores the original primitive inputs: at the old pivot recover the unused carried bit, and at its nonpivots recover the copied outputs.

To prove preservation of the infinite fair product law, let \(A\) be any finite set of primitive coordinates. Close it under the full blocks owned by its ports and under all the source mask ports of those blocks. Each block is finite and its sources have strictly decreasing hull rank, so this closure is finite (induct on the largest rank). Both transformations, restricted to the closure, depend only on primitive coordinates in that closure. There they are inverse permutations of the finite Boolean cube. Its uniform law is preserved, and hence the law of the coordinates in \(A\) is preserved. As this holds for every finite \(A\), uniqueness from finite cylinders proves invariance of the full primitive product law.

The new pivots we use will be measurable functions of the markers alone: each finite cluster is a finite certificate, and a pivot can be chosen deterministically by ordering its ports. The primitive transformation is therefore jointly measurable in markers, seeds and primitive bits. For each fixed marker and seed configuration it preserves the fair primitive law. Applying Fubini to indicators shows that the joint product law of all three input families is preserved as well.

Fix \(L,R\) as in the question, with \(i=1\) or \(2\). Call a block complete if all its ports are in \(L\cup R\). Since its carrier \(N[C]\) is connected and no graph edge spans the missing coordinate layer, a complete block lies wholly in one side. In every incomplete block, move the pivot to an omitted port, choosing it from the finite block; for complete blocks keep the original pivot. All observed ports of incomplete blocks now copy their primitive inputs directly, as do the free ports.

Every complete block lying in a side has its full certificate on that side, and its hull also lies there: a site beyond the side's bounding coordinate has an infinite coordinate ray avoiding \(C\). All its source sites and smaller owners lie in the same side. In particular its coefficient seeds and all fixed label terms are side-local. By induction on hull rank the observable output on either side depends only on the input coordinates on that side. This is actual locality, not conditional independence given an unknown common marker geometry: changing markers on the other side cannot change a complete block's certificate, and all other observed mask ports copy the input bits. The two side restrictions are measurable functions of disjoint independent coordinate families in the transformed product law. They are therefore independent. Pivot invariance identifies this law with the original field law. This proves precisely the requested independence across one missing coordinate layer.

## Recovering every finite deletion

Fix a finite deleted set \(F\). Enlarge it to a finite neighborhood containing its graph neighbors, and take the union of all open clusters meeting that neighborhood. This is finite almost surely. Choose an open circuit sufficiently far outside this larger finite region, enclosing it. The entire finite open cluster \(C\) containing the circuit cannot meet the forbidden union, because it would then be one of the excluded clusters, whereas its circuit lies outside that union. Thus 

\[
F\subset J(C),\qquad N[C]\cap F=\varnothing.
\]

The first inclusion follows because the circuit separates \(F\) from infinity and \(C\) avoids \(F\) and its neighbors. The circuit can be arbitrarily large. By adding earlier seed banks to the forbidden region at successive choices, one can find infinitely many such clusters with disjoint banks and with \(q(C)\) larger than both coordinate spans of \(F\). Each choice is made entirely from the markers.

For an eligible \(C\), the coefficient row \((\kappa_C(z,b))_{(z,b)\in F\times\{0,\ldots,8\}}\) uses distinct seed sites. Indeed, two sites of \(F\) with the same residues modulo \(q(C)\) differ by a multiple of \(q(C)\) in both coordinates, but each difference has absolute value smaller than \(q(C)\). Therefore the sites coincide; distinct bit indices use distinct mixed-radix indices. The rows from different selected clusters use disjoint seed banks. Conditional on the markers they are independent uniform words of length \(9|F|\). Every specified unit word occurs almost surely by the second Borel–Cantelli lemma: its probability is \(2^{-9|F|}>0\) in each trial. The assertion is vacuous for \(F=\varnothing\).

For a cluster whose coefficient row is the unit word at \((z,b)\), equation (1) yields exactly \(X_{z,b}\) by subtracting the contributions on \(J(C)\setminus F\) from the block parity. All of the block, certificate and seeds are outside \(F\). In particular the decoder need not know any deleted marker. Define it by inspecting every finite candidate \(C\) having the stated geometric conditions and an exterior certificate that it is a full open cluster. Return \(1\) precisely if some such \(C\) has the specified unit row and computed residual \(1\), and return \(0\) otherwise. Any witness gives the correct bit by (1), and almost surely at least one unit row exists. Each witness test depends only on finitely many exterior coordinates, and there are countably many finite \(C\). Thus the decoder is measurable in the exterior of \(F\). For each good marker configuration the seed-bank argument gives almost-sure recovery in the seed coordinate, for every primitive input. No measurable selection of the bank sequence is needed: the decoder success event is jointly measurable, and its fibers have probability one. Fubini yields almost-sure recovery under the original joint law.

For each site and bit take the limsup of the decoded bits along an increasing finite box exhaustion. Since the decoders are countable, almost surely they all agree with the desired bit once the box contains the site. The limsup is measurable in the raw exterior of every finite deletion: eventually each box contains that deletion, and omitting finitely many initial terms does not change the limsup. Consequently this is a representative measurable in the raw intersection itself, not just in the intersection of completed sigma-fields. The countably many coordinate representatives combine to give a field-valued tail-measurable version of \(X\).

## All dimensions

For \(d\ge2\) identify \(\mathbb Z^d\) with \(\mathbb Z^2\times\mathbb Z^{d-2}\), and place independent copies of the planar field on the slices with the last \(d-2\) coordinates fixed. For \(d=2\) there is a single slice. A translation of the lattice permutes the slices and translates each planar field by the same vector, preserving the product law.

For either of the first two coordinate directions, the two halfspace restrictions in a single plane are independent. The full pairs from distinct slices are jointly independent. In a pair of finite cylinder events let \(S,T\) be the respective slice supports. In every \(i\in S\cap T\) the probability of the paired restriction event factors by planar halfspace independence; at other slices one factor is absent. Multiplying over \(S\cup T\) gives the product of the two separate cylinder probabilities. The generating cylinder systems and the pi–lambda theorem extend this equality to the entire two families. In any remaining direction the opposing halfspaces use disjoint groups of independent slices.

For an arbitrary finite deletion \(F\), its restriction to each slice is finite. Composing a slice's planar tail representative with restriction to that slice is measurable with respect to the exterior sigma-field of every such \(F\), and equals the desired coordinate almost surely by the marginal law of the slice. Taking the countable collection of all these representatives gives the requisite field-valued map for the full tail. The nine-bit alphabet and fair-marker nondegeneracy survive. This proves Theorem 1 for all \(d\ge2\).

## Probability inputs and antecedents

For clarity, the standard measure facts used in this argument are the following. First, the countable fair product law exists by the extension theorem from consistent finite-coordinate laws; its cylinder probabilities are \(2^{-|A|}\) for a prescribed word on a finite set \(A\). Consistency follows by summing the two possible values of each missing bit, and uniqueness from the generating cylinder pi-system. Relabeling coordinates preserves cardinalities, taking independent products multiplies the finite cylinder probabilities, and disjoint coordinate restrictions are independent by factorization and the pi–lambda theorem. Independent occurrences of a prescribed finite word on disjoint banks follow by Borel–Cantelli. These are the extension, uniqueness, independence and Borel–Cantelli results in Durrett ([Thms. A.3.1, 2.1.6–7, 2.1.9–11, 2.3.7](https://doi.org/10.1017/9781108591034)); see the [author's fifth-edition manuscript, p. 464](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=472), and pp. 47–48, 70 for these statements. The planar field space is a countable product of finite discrete sets; it is standard Borel, and can be coded injectively in a ternary Cantor set by enumerating the bits. Thus the same countable extension theorem applies to independent copies of any planar law. Invariance under reindexing and common measure-preserving coordinate maps, and independence for disjoint groups or for two independent restrictions in each slice, all follow from their finite joint cylinder probabilities, as used in the proof. Fubini is applied only to measurable events ([Thm. 1.7.2](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=46)). The remaining input is precisely Werner's critical triangular percolation circuit estimate and its consequences established at the start of the construction.

The parity idea precedes this result: Bradley's Proposition 1 ([pp. 594–596](https://doi.org/10.1090/S0002-9939-1994-1219721-3)) gives a nonstationary binary field and attributes the parity argument to David Freedman; the stationary real-valued example in Theorem 1 uses a stationarization attributed to Olshen (p. 597). Here percolation places and certifies the parity checks in a translation-covariant way, while the independent seeds on enclosing clusters give a fixed finite alphabet. Burton, Denker and Smorodinsky ([1996](https://doi.org/10.1007/BF02761036)) constructed finite-state bilaterally deterministic strongly mixing *sequences*; this does not give the coordinate-halfspace independence required here in \(d\ge2\).

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/78b7e24ef93697fadc2a8682b8f82d8d65c9e4bf/results/probability-and-statistics/burton-bradley-finite-tail-field/lean) verifies Theorem 1 on the actual product field space \((\{0,1\}^9)^{\mathbb Z^d}\), including the finite alphabet, invariance under every integer translation, independence of the stated halfspace restrictions, and a field-valued representative measurable in the raw tail and almost surely equal to the original field. Its three explicit established inputs are the fair countable product properties, the two critical-percolation consequences of Werner's circuit estimate, and the countable iid product construction and factorization properties for copies of a planar law. Their applicability is justified above. Lean proves the parity assignments, finite pivot permutations and law preservation for the constructed field, recovery, measurable representatives and dimension extension. No other additional mathematical assumption is used.

## AI Usage

OpenAI Dot developed the percolation masks and residue-seed reconstruction, replaced the conditional character argument by the finite pivot permutation, and formalized the proof in Lean.

## AI Reviewers

Independent OpenAI reviewers checked the original and revised mathematical arguments. The reviewer of this revision checked the original question and the three established probability inputs, and rebuilt all eighteen Lean modules.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/probability-and-statistics/burton-bradley-finite-tail-field/note.pdf) used conditional Fourier characters. Now we use finite pivot permutations and justify measurability and independent copies explicitly, with precise citations to the three classical inputs. The statement is unchanged.

## References

1. Richard C. Bradley. On regularity conditions for random fields. *Proceedings of the American Mathematical Society*, 121(2):593–598, 1994.  
   [doi:10.1090/S0002-9939-1994-1219721-3](https://doi.org/10.1090/S0002-9939-1994-1219721-3)
2. Richard C. Bradley. Basic properties of strong mixing conditions. A survey and some open questions. *Probability Surveys*, 2:107–144, 2005.  
   [doi:10.1214/154957805100000104](https://doi.org/10.1214/154957805100000104) · [arXiv:math/0511078v1](https://arxiv.org/abs/math/0511078v1)
3. Robert M. Burton, Manfred Denker, and Meir Smorodinsky. Finite state bilaterally deterministic strongly mixing processes. *Israel Journal of Mathematics*, 95:115–133, 1996.  
   [doi:10.1007/BF02761036](https://doi.org/10.1007/BF02761036)
4. Rick Durrett. *Probability: Theory and Examples*. Fifth edition, Cambridge University Press, Cambridge Series in Statistical and Probabilistic Mathematics 49, 2019.  
   [doi:10.1017/9781108591034](https://doi.org/10.1017/9781108591034)
5. Wendelin Werner. Lectures on two-dimensional critical percolation. In *Statistical Mechanics*, IAS/Park City Mathematics Series 16, pp. 297–360, American Mathematical Society, 2009.  
   [doi:10.1090/pcms/016/06](https://doi.org/10.1090/pcms/016/06) · [arXiv:0710.0856v3](https://arxiv.org/abs/0710.0856v3)
