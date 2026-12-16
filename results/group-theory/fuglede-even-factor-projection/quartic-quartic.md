# Removing the even factor of a cyclic spectral pair: two fourth powers (Fuglede, 1974)

Alexey Kravatskiy · 16 December 2026  
Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems  
Posted by Alexey Kravatskiy · Assisted by OpenAI Dot

**Abstract.** Let \(p\) and \(r\) be distinct odd primes and \(b\ge0\). We prove that every odd-cardinality spectral pair on \(C_{2^b}\times C_{p^4}\times C_{r^4}\) preserves its character pairing after projection onto the two odd factors. In particular, spectrality and translational tiling are equivalent for odd-cardinality subsets of this group. The proof combines three reductions for character matrices with an exclusion of every primitive nonperiodic pair. In the disconnected case, two genuine Gram inequalities contradict a rank bound over characteristic two.

## 1. Statement and reductions

For a finite abelian group \(G\), a pair \(A\subset G,B\subset\widehat G\) is spectral when \(H=(\chi(a))_{a\in A,\chi\in B}\) is square and \(HH^*=dI\), where \(d=|A|=|B|\). We use the product cyclic pairing. The actual subsets before projection are denoted by \(\widetilde A,\widetilde B\), and the odd projections by \(A,B\). A genuine comparison is an orthogonality equation in the actual character matrix; an ordinary comparison omits the even marks. Write the odd order of a difference as \((p^i,r^j)\), with \(1\) corresponding to exponent zero. The ordinary order is a zero if the Fourier transform vanishes at all frequencies of that order.

\begin{theorem}
For every \(b\ge0\) and distinct odd primes \(p,r\), an odd-cardinality spectral pair in \(C_{2^b}\times C_{p^4}\times C_{r^4}\) projects injectively to an ordinary spectral pair in \(C_{p^4}\times C_{r^4}\), with the two given masks.
\end{theorem}

Both projections are injective. Otherwise a genuine character comparison gives a vanishing sum of \(d\) dyadic roots; the corresponding mask is divisible by \(\Phi_{2^s}\) for \(s\ge1\), which gives \(2\mid d\) on evaluating at one. Reducing the actual equations modulo a prime over \(2\) gives the invertible projected character matrix over \(\overline{\mathbb F}_2\): every dyadic mark maps to one, odd roots retain their orders, and the negative-exponent transpose is its inverse. This binary statement alone is not the ordinary complex projection theorem.

We first remove all proper-coset and periodic cases. The lower case with exponents \(4,3\), in either prime order, is proved in [the earlier quartic-by-cubic notes](https://github.com/alexlegeartis/MathNotSlop/tree/dfdd8f3add529e7399bdeb0bd4922be514c115d5/results/group-theory/fuglede-even-factor-projection).

1. If one odd prime does not divide \(d\), apply [the missing-prime projection result](https://github.com/alexlegeartis/MathNotSlop/blob/dda51d86a73ea6437cbda605c5e086f55efbeb14/results/group-theory/fuglede-even-factor-projection/solution.md#missing-odd-primes). It uses unused-prime elimination, as in Uyar's Lemma 1, and restores the original labels on both odd masks.
2. If an odd low digit of either mask is constant, translate it to zero, divide that coordinate on that side by the prime and reduce the other side modulo the preceding power. The character matrices differ by row or column scalars. There are no duplicate rows or columns in the quotient since those would be proportional in the original matrix. Apply the lower theorem and reverse the same character comparison.
3. If either odd projection is invariant under a highest-digit shift, use the genuine contraction in Appendix A. Each resulting pair retains its marks and is covered by the lower theorem. Ordinary orthogonality for the original pair follows within slices by reconstruction and between slices by cancellation on the complete highest-digit cycles.
4. We will also remove an internal digit when it is a function of its lower prefix. The [reciprocal digit-deletion lemma](https://github.com/alexlegeartis/MathNotSlop/blob/dfdd8f3add529e7399bdeb0bd4922be514c115d5/results/group-theory/fuglede-even-factor-projection/appendices-standalone.tex) applies its lower theorem to a family of shifted genuine pairs. If digit \(k\), counted from zero, is fixed by its lower prefix at exponent \(a\), delete it and delete digit \(a-1-k\) on the opposite mask. Allow the top \(k\)-digit block on that opposite mask to shift independently in each prefix through the digit to be removed. An exceptional old order \(p^{k+1}\) forces separate zeros in the shorter prefixes because the deleted digit had only one value in each. Varying the shifts realizes every smaller reciprocal order, and Fourier inversion restores the ordinary comparisons. This step uses the genuine lower pairs, not a lift chosen arbitrarily from a binary quotient.

We are left with primitive masks (both odd low digits vary), neither with a highest-digit period, and with \(pr\mid d\). Exchange the names of the primes so \(p<r\). The **top graph** of a mask joins two points when both their low odd digits differ. A top plane is obtained by fixing all but the two highest odd digits. We use the maximal-order lemma proved in Appendix B: a realized odd order is an ordinary zero of the opposite mask if all strictly higher coordinatewise orders already are such zeros.

## 2. The disconnected case


### Preliminaries and topology

Both odd projections are injective: otherwise an actual row/column difference purely in \(C_{2^b}\) forces a vanishing dyadic-root sum with an odd number of terms, impossible by the value 2 of the minimal polynomial at 1. The projected character matrix is invertible over \(\overline{\mathbb F}_2\). Indeed start with the genuine equations \(HH^*=dI\); reduce the dyadic roots to one and the odd roots to primitive roots of the same odd order in characteristic two (these orders are prime to two). Apply this to the signed exponent evaluations in \(H^*\) as written. The result is the projected matrix \(V\) times its transposed negative-exponent matrix, equal to \(I\) since \(d\) is odd. There is no claim of a complex conjugation involution in the residue field.

By primitivity each opposite mask has some difference of full odd order \(p^a r^c\). Indeed if no cell-pair differed in both low digits, the whole low-digit support would lie in one low row or low column. The maximal-ordinary-zero theorem, specialized to the full odd order (no higher hypotheses), gives ordinary complex vanishing there on both masks. Consequently each top plane (fix all but the highest digits of each odd factor) is a \(0/1\) additive array over the integers, by the tensor cyclotomic coefficient comparison. Such a table is constant along one axis: a nonzero row difference is \(\pm1\), forcing both those rows constant, and hence all columns aligned; alternatively the rows coincide. Thus every top plane can be partitioned into parallel highest-digit cycles, with either choice on a full plane. Lack of both types of projected global period further implies that each mask has a proper \(p\)-line and a proper \(r\)-line (here a proper line lies in a nonfull, nonempty parallel plane with at least one whole parallel line absent). A proper line of the opposite mask supplies a genuine pure odd order \(p\) or \(r\), regardless of its even marks. Reduction at 2 supplies corresponding binary zeros. Hence every low \(p\)- or \(r\)-digit population is odd: the primitive prime coefficient relation makes them all equal modulo 2 and the total is odd. In particular all low digits of both masks are used.

Suppose the top graph of \(A\) is disconnected. Fix an edge and its connected component. A cell outside this component must be nonadjacent to each endpoint; only the two other corners of their rectangle are possible. If both other corners are occupied outside the component, they form an edge, and every vertex of the original component must avoid both; only the original two corners then remain. Thus the entire support would have only two rows and two columns, impossible since it uses all \(p\ge3\) and \(r\ge5\) labels. Otherwise exactly one corner is occupied outside the edge component. The support lies in its row and column, since the original component is nonadjacent to that corner. Each noncentral row and each noncentral column is nonempty; the two arms together form a single connected component (every one of its horizontal-arm vertices is adjacent to every vertical-arm vertex). All points of the central cell are isolated. Call its population \(M\).

### Binary rank bound on the cross

Partition \(B\) into \(u\) complete highest-\(p\) lines and \(v\) complete highest-\(r\) lines, independently plane by plane. Their cardinalities sum to \(d=p u+r v\). Perform an invertible Fourier transform on the corresponding columns of the binary projected matrix separately within each line. For a \(p\)-line with fixed lower \(p\)-prefix and all other coordinates fixed, its column at high digit \(x\) evaluated at an \(A\)-row is its representative column multiplied by \(\zeta_p^{x i}\), where \(i\) is the \(A\)-row's low \(p\)-digit. Taking the \(k\)-th Fourier combination of those \(p\) columns gives zero outside the rows with \(i=k\), and the representative column on them (up to a common nonzero scalar). The transform is invertible since \(p\) is odd and the root is primitive in characteristic 2. Likewise each transformed \(r\)-line gives one column supported on each low \(r\)-digit class. Since all transformed columns of an invertible matrix remain linearly independent, every low \(p\)-row has at least \(u\) points and every low \(r\)-column has at least \(v\) points.

Below, the genuine comparisons show that the noncentral row masses are a common \(R\), and the noncentral column masses a common \(C\). The rank bound then gives
\[
  d=p u+r v\le pR+rC.
\]
But for the cross \(d=(p-1)R+(r-1)C+M\), so \(M\le R+C\).

### Genuine Gram lower bound, without phase flattening the center

Fix a proper \(p\)-line in \(B\). For each true \(A\)-top edge, the weighted table on each \(B\) top plane is additive over the dyadic cyclotomic field. On the proper plane of the chosen line there is a whole empty parallel line, so the weight is constant along the selected \(p\)-line. Consequently for a pair of its points their even difference has constant phase on the entire \(A\)-arm component: for any two neighboring arm points the ratio is one, and a path propagates this. No comparison with an isolated center point is made.

Normalize each phase by its value at one fixed arm point. The genuine comparison for the pair in \(B\) is now pure odd order \(p\) with normalized phase 1 on the arms. Comparison of the coefficients of a primitive \(p\)-root shows that all noncentral \(A\)-rows have the same population \(R\), and the normalized center sum is \(R-S\), where \(S\) is the horizontal-arm population in the central \(p\)-row. Likewise an opposite proper \(r\)-line yields all noncentral column populations equal to \(C\), with normalized center sum \(C-(p-1)R\). Thus \(S=(r-1)C\).

For the \(p\) \(B\)-points of the chosen \(p\)-line, build their vectors of even characters on \(A\)'s center, each normalized by its value at the same arm point. Their Gram has diagonal \(M\) and every off-diagonal \(R-(r-1)C\), by the genuine coefficient comparison for every distinct pair (all have the same pure odd order, and primitive units do not change the equality of the coefficient vector). Positivity on the all-ones vector yields
\[
  M\ge (p-1)((r-1)C-R).
\]
The \(r\)-line gives \(M\ge (r-1)((p-1)R-C)\). Dividing and adding,
\[
  M\left(\frac1{p-1}+\frac1{r-1}\right)
  \ge (p-2)R+(r-2)C.
\]
The coefficient on the left is at most \(3/4\), whereas the right side is at least \(R+C>0\). This contradicts \(M\le R+C\) from binary rank. Therefore \(A\) cannot have a disconnected top graph. Symmetry disposes of \(B\), whether originally one cross or two. No effective phase equality on the center was assumed.



## 3. Both top graphs connected: common refinements and the large prime gap


Use digits \((i,h,l,x)\) of the \(p\) factor and low-to-high digits in the \(r\) factor. Full ordinary order \((p^4,r^4)\) survives by maximal-order descent. Thus each top plane is an additive \(0/1\) array over the integers, so it is empty, full, or a union of proper parallel complete lines. A mask with no proper line of one orientation is periodic in the other orientation; hence each has both types of proper line. On every true top edge the same plane is an additive complex weighted table. Its whole missing parallel line forces equality along each of its occupied proper lines. Paths in the connected opposite top graph make the even marks on such a line equal against *all* differences in the opposite mask. An equal-phase pure \(p\) pair on a proper line gives exact ordinary low-\(p\) populations \(rn\) in that opposite mask, and a pure \(r\) pair gives exact low-\(r\) populations \(pn\). This applies in both directions. In particular each low-\(p\) row meets at least two low-\(r\) columns since \(rn>pn\).

### 3.1. First refined order

If \((p^3,r^4)\) were absent in either mask, the digit \(h\) would be fixed as a function of its low \(p\) digit \(i\): any two different low-\(r\) columns within that \(i\) must have equal \(h\), and their comparison also forces every point of each column to have that \(h\). Reciprocal true digit deletion then closes by the published lower theorem. Thus assume both masks realize \((p^3,r^4)\). Since the sole strictly larger order is \((p^4,r^4)\), maximal-order descent gives the ordinary zeros at \((p^3,r^4)\) on both masks.

Fix a proper \(p\)-plane in \(A\). After fixing its lower two \(p\) digits \((i,h)\) and lower three \(r\) digits, the local indicator on the \(p^2\) suffix and \(r\) final digit has all mixed ordinary zeros, by localization of \((p^3,r^4)\) and \((p^4,r^4)\). Therefore it is additive \(U(l,x)+V(y)\). The proper plane has an occupied and a missing \(r\)-high position, so \(V\) varies. A \(0/1\) additive table cannot vary on both axes. Thus there is a whole \(p^2\) tube at the fixed \(r\) coordinate (varying \(l,x\)), with a common missing \(r\)-high line \(y'\) at all \(l,x\). In particular each uppermost \(p\)-line within this tube is proper.

### 3.2. Refined graph and exact populations

Let \(G_i(B)\) denote the graph in one fixed low-\(p\) row \(i\) of \(B\), with edges differing both in \(h\) and in the low \(r\)-digit. These are exactly order \((p^3,r^4)\) within that row. For any edge, its weighted comparison in the tube's fixed lower \(p\)- and \(r\)-prefixes folds \(x\) and compares the additive weighted \(l\)-by-\(y\) table. Within each tube line the phase is constant in \(x\) by top connectedness; the common missing \(y'\) forces the folded tube entry \(p\) times its phase to be independent of \(l\). Hence for any two \(A\)-tube points differing at \(l\), the even difference gives a weight on \(B\) that is constant along edges of \(G_i(B)\), for each \(i\). Such a tube pair has pure odd order \(p^2\), whatever their high-\(p\) digit. Its genuine comparison gives equal weighted sums for all \(p\) middle digits \(h\) separately at every \(i\). Reducing modulo two proves that all \(h\) populations in a fixed \(i\) have the same parity, and every one is odd since the \(i\)-row total \(rn\) is odd. Thus \(G_i(B)\) uses all \(p\) middle labels, plus at least two \(r\)-low columns as above.

The nonalignment graph on this cell support is connected or has its support in a cross with occupied center. Indeed, a cell isolated from a chosen edge component must be one of the two opposite rectangle corners. If both such corners lie outside that component, they form an edge and the full support uses only two rows and two columns. This is excluded here because \(p\ge3\) middle rows are occupied. One remaining corner forces a cross, whose arms form the one edge component.

Suppose there is a cross. Fix the tube's pure \(p^2\) pair, and dephase its weights at an arm point; all arms have weight 1. The exact \(p^2\) comparison at prefix \(i\) gives a common offcenter middle-row mass \(R\); write \(S\) for the total mass of the arm in the central middle row away from the central low-\(r\) column, and \(M\) for the center mass. The weighted center sum is \(R-S\). The same \(R,S,M\) apply to every pure \(p^2\) pair obtained by choosing the \(p\) different \(l\)'s in the tube (at a fixed \(x\)). Their dephased weighted center sums are Gram entries of the corresponding \(p\) vectors of dyadic characters on the center: use one fixed arm point to dephase each vector individually. The common offdiagonal is real \(R-S\), the diagonal \(M\). Positivity on the all-ones vector gives
\[
 M\ge (p-1)(S-R).
\]
But the central low-\(r\) column has total mass \(pn\) across all \(i\), so \(M+(p-1)R\le pn\). Hence \(S\le pn/(p-1)\). In row \(i\) the total is \(rn\), and only \(S\) lies outside that central column, so \(S\ge(r-p)n\). This contradicts \(r\ge p+2\). Thus every refined graph is connected; the weighting for the chosen \(p^2\) test is constant on the entire row, and the exact counts in every \((i,h)\) are \(rn/p\). Interchanging \(A,B\) proves the same on the other side.

### 3.3. Second refined order and the gap

If \((p^2,r^4)\) is realized in either mask, the already proved larger ordinary zeros give that zero in the opposite mask by maximal-order descent. Apply the same localization as in Step 1, retaining the whole \(p^3\) suffix at fixed low \(i\): the local ordinary indicator has all mixed zeros, so a proper \(p\)-plane forces a complete \(p^3\) tube at one full \(r\) coordinate. There is an opposite point in the *same* low-\(p\) row but another low-\(r\) column, because the row is nonexclusive. Comparing this point to points in the tube realizes every \((p^u,r^4)\) for \(u=0,1,2,3\). The top order \(u=4\) is already present in the primitive mask. Ordinary reconstruction is not needed here: the genuine comparisons yield all these binary zeros on the other mask, which together force a projected \(r\)-period. Specifically for each fixed lower \(r\)-prefix, all Fourier coefficients (in the \(p\) coordinate) of the difference of two \(r\)-top-digit fibers vanish in characteristic two, by the primitive \(r^4\)-coefficient comparison. The fibers are binary, so Fourier invertibility over the odd group makes them equal as sets. This is the forbidden period. Consequently \((p^2,r^4)\) is absent from both.

In either mask, in a fixed \(p\)-prefix \((i,h)\) meeting two low-\(r\) columns, absence of \((p^2,r^4)\) makes its digit \(l\) constant, by comparing to the other column. If \(r>p^2\), every such prefix necessarily meets at least two columns because its exact mass \(rn/p\) exceeds the total mass \(pn\) of a single column. Thus \(l\) is fixed as a function of the lower \(p\) prefix throughout one mask (indeed both). Apply genuine reciprocal deletion to \(l\) and the opposite reciprocal digit, with the shifted choices restoring all exceptional orders. The lower quartic-by-cubic theorem now makes the given pair ordinary; no assumed binary lift was used.



## 4. Both top graphs connected: the small prime gap


 Let \(p<r\le p^2\) be distinct odd primes and let a genuine spectral pair of odd size in \(C_{2^b}\times C_{p^4}\times C_{r^4}\) project to primitive, nonperiodic masks \(A,B\), both with connected top graphs. Assume we are in the residual branch after any genuine reciprocal fixed-digit reduction. Write \(d=prn=p^2rt\). From the earlier connected proof: each low-\(p\) row has size \(rn\), each low-\(r\) column has size \(pn=p^2t\), every refined \(p\)-prefix \(u=(i,h)\) has mass \(rt\), and each mask has ordinary zeros at \((p^4,r^4)\) and \((p^3,r^4)\), realizes both orders, and omits \((p^2,r^4)\). A nonexclusive \(u\) (meeting distinct low-\(r\) columns) has the next \(p\)-digit \(l\) fixed and is projected \(r\)-periodic; a prefix with a proper \(p^2\)-tube is exclusive to one low-\(r\) column. Every proper p-oriented top plane propagates to proper \(p^2\)-tubes (varying \(l,x\), last two \(p\) digits, at fixed actual \(r\) coordinate). All such tubes have a common missing \(r\)-high position in their own \(r^3\) prefix. Every row \(i\) meets at least two \(r\)-low columns. By exact counts both masks have at least one nonexclusive \(u\) (otherwise a column's mass \(p^2t\) would be a multiple of \(rt\)), and \(r\mid t\) (contributions to a column from exclusive prefixes are whole \(rt\) and from others are multiples of \(r\)).

**Result.** In this residual branch \(t=p^2r\), hence
\[
 d=p^4r^2.
\]
Each prefix containing any proper \(p^2\)-tube has exact population \(t\) for each \(r\)-middle digit \(k\) in its unique low-\(r\) column; where it has proper \(p^2\)-tubes at \((j,k)\), it contains precisely one such tube at each lower full \(r\)-prefix \((j,k,L)\) (varying \(L\)) and no other points at that \((j,k)\). Both masks realize \((p^2,r^2)\) and \((p^2,r^3)\). This still does not resolve the residual cardinality case or the disconnected-top-graph branches.

### 4.1. Genuine tube selectors

The even phases within a proper \(p^2\)-tube are constant along its highest-\(p\) lines against every difference in the opposite mask, by connected top graphs. The earlier refined comparison at \((p^3,r^4)\) folds the highest \(p\) digit and uses the missing \(r\)-high position of the proper tube; it aligns the next-to-highest digit phase against each refined graph edge. Those refined graphs are connected in every opposite low-\(p\) row. Thus if two points of a tube differ only in the upper two \(p\) digits, their relative phase is constant against all opposite rows inside any fixed low-\(p\) row (possibly different gauges between distinct rows).

Here is the exact selector statement, including normalization. On the characters of the opposite set, take the span of the rows indexed by a particular \(p^2\)-tube. Fix its representative with high \(p\) digits zero (the tube guarantees it exists). Fourier combinations over the highest \(p\) digit \(x\) first localize a row in this span to any chosen opposite low-\(p\) digit \(i\), because the highest-digit phase ratio is the usual \(p\)-root of unity and has no even distortion on differences (any overall row scalar is harmless). Inside that slice, the variation of \(l\) has equal even phase up to an \(i\)-dependent but point-independent scalar, so Fourier combinations over \(l\) localize further to any opposite refined \(p\)-prefix \((i,h)\). After dropping possible nonzero constants, the resulting vector is exactly the representative character restricted to that prefix. Distinct tubes yield orthogonal row spaces in the actual character matrix, so their localized representative vectors are orthogonal in *each* opposite refined prefix. In particular, for two tubes in the same source refined \(p\)-prefix, choose identical full \(p\)-representatives; the localized Gram on an opposite prefix is the weighted comparison in the \(r\) coordinate alone.

Consequently no two proper \(p^2\)-tubes of one refined prefix have the same \(r\)-label modulo \(r^3\). If they had distinct \(r\) labels with that same lower label, their pure \(r\)-difference would give a localized zero on an exclusive opposite prefix. The odd phase is constant there because that prefix has one low-\(r\) label. Its population \(rt\) is odd, so its sum of dyadic roots cannot vanish. Equal actual \(r\) labels would be the same projected tube.

The same selector argument shows one may authentically flatten the even marks within a single proper \(p^2\)-tube, if needed: each original tube row span is the direct sum of the same one-dimensional representative directions on all opposite \(p^2\) prefixes. After replacing all its marks by the representative's mark, the new tube rows span exactly those directions by ordinary two-digit Fourier inversion. The exact uniform population \(rt\) in each opposite \(p^2\) prefix gives the orthonormality of the new tube rows (before the character matrix normalization their Gram is \(dI\)). Other rows remain orthogonal because the span did not change. This statement does not say the old labels had to be literally equal.

### 4.2. Two necessary mixed orders; full-plane classification

At any exclusive prefix, the proper \(p^2\)-tubes and the remaining full \(r\)-lines disjointly partition the projection. To see this, localize the two ordinary upper zeros: at fixed \(p\)-prefix and \(r^3\)-prefix the indicator is \(U(l,x)+V(y)\), and \(0/1\) values force it to be one-axis. A nonconstant \(V\) gives proper \(p^2\)-tubes; the other orientation consists of \(r\)-lines and includes a fully filled cube. Thus the number of proper tubes in a prefix containing one is a positive multiple of \(r\), by comparing \(rt=p^2u+r v\).

If \((p^2,r^3)\) were absent in a mask, any prefix containing a proper tube would be at one single \(r\)-middle \(k\): vary \(l\) inside that tube to compare with a point at a different \(k\). The tube labels are distinct modulo \(r^3\), so there could be at most \(r\), and hence exactly \(r\) (one per \(L\)). All lower \(r^3\)-parents at that \(k\) are occupied by a proper tube, leaving no \(r\)-lines there, and no other \(k\) is available. This would give \(rt=p^2r\), contradicting \(r\mid t\). If instead \((p^2,r^2)\) were absent, every \(k\) with a proper tube permits only one \(L\) for any other point of the prefix, by the same \(l\)-variation. At most \(r\) distinct lower tube labels then forces exactly one \(L\) at every \(k\), with no remaining \(r\)-lines. Again contradiction. Thus both mixed orders occur on each side. Here \(r\)-line exclusion at a proper tube's own \(r^3\) parent follows from the localized \(0/1\) decomposition, not a claim about merely sharing an actual \(r\) coordinate.

For any full TOP plane, choose the maximal even exponent realized on opposite top edges. The opposite top graph is connected; hence this maximal exponent describes the effective resolution of every opposite mark difference. The full plane's effective dyadic phase matrix is additive, with every entry of modulus one. It is either one-axis or a two-by-two rectangle \((u,v;-v,-u)\) by the intersection of two unit circles. A rectangle has repeated classes on each odd axis. In either that case or a repetition on the active axis of a one-axis matrix, there are two positions on each axis in a same-phase \(2\)-by-\(2\) grid (on the other axis use constancy if one-axis). Their differences give genuine pure \(p\), pure \(r\), and mixed \(pr\) zeros with phase constant on the entire opposite mask. Exact low-grid Fourier inversion then gives all opposite coarse populations \(n=pt\). This is impossible: the opposite has a proper \(p^2\)-tube in a single exclusive refined prefix of mass \(rt>pt\). Consequently every full top plane has a *one-axis injective* effective table: either \(p\)-active, hence \(r\)-flat, or \(r\)-active, hence \(p\)-flat.

### 4.3. All \(r\)-lines are phase-flat within every opposite low-\(p\) row

Consider a projected \(r\)-line in a block with lower \(p\)-prefix length two and lower \(r\)-prefix length three fixed. Proper \(r\)-lines are already flat against every opposite difference by top connectedness. The only issue is a line in a full top plane. Let \(e_1\) be the largest even exponent realized on opposite \((p^3,r^4)\) edges (possibly zero). Connectedness of each refined graph implies that every difference within any opposite low-\(p\) row has even order at most \(2^{e_1}\), since a path expresses it as a sum of such edge differences.

Take a comparison at that effective resolution and fold the highest \(p\) digit. The profiles \(G_l(y)\), sums of its \(p\) weights, satisfy additivity in \(l\) and \(y\) by the cyclotomic comparison. If any \(l\)-plane is empty, proper \(r\)-type, or full but \(p\)-active, its folded profile is constant in \(y\). (In a region containing a full plane the localized \(0/1\) decomposition precludes proper \(p^2\)-tubes, so these are the only non-full possibilities.) Then all profiles are constant. For a full \(r\)-active plane its profile is \(p\) times the \(y\)-phase, so its lines are flat at resolution \(2^{e_1}\) as required.

The remaining case is an entirely full \(p^2\)-by-\(r\) block, all top planes \(r\)-active globally, with all profiles \(p\) times unit-root sequences, nonconstant but translates of each other. If they have at least three distinct profile values, two distinct translates are impossible by the unit-circle intersection bound. Thus the phase sequence is identical at all \(l\) (and independent of \(x\) globally). Every fixed high-\(r\) point now forms a \(p^2\)-tube compatible with the selector proof of Section 4.1, even if its containing projected cube is full. Two of these at different \(r\)-high positions contradict the exclusive-prefix localized Gram argument of Section 4.1. If the profiles have exactly two values, their common two \(y\)-classes each have the same profile membership across \(l\). For a fixed difference of two unit roots there are at most two ordered pairs realizing it; since \(p\ge3\), pick two distinct \(l\)'s with identical profile. Since \(r\ge3\), pick two distinct \(y\)'s from one profile class. All their even ratios are trivial on differences *within any opposite low-\(p\) row*. For each \((l,y)\) the highest-\(p\) line is globally flat. Its ordinary \(p\)-Fourier selector produces the representative vector restricted to any opposite low-\(p\) row \(i\), as explained in Section 4.1. Comparing the chosen two \(y\)'s at one \(l\) gives an ordinary pure \(r\) zero on that row (even factor is a single overall phase there). Comparing two chosen \(l\)'s and two chosen \(y\)'s gives an ordinary mixed \((p,r)\) zero on the \((h,r\text{-low})\) digits of that row: the source odd \(p^2\)-difference reduces to a primitive \(p\)-character on \(h\) in a fixed low \(p=i\) slice. These two comparisons, with their Galois conjugates, imply uniform exact counts over the low-\(r\) columns for *each* opposite refined \(p\)-prefix, by Fourier inversion in \(h\). This contradicts the existence of an exclusive prefix. The root-pair assertion follows either by the two-circle intersection bound for prescribed difference, or direct geometry; if the difference is antipodal there is only one pair, which also permits the choices above.

Thus in all cases each projected \(r\)-line is flat at \(e_1\), and hence against all opposite differences within any fixed low-\(p\) row. This does not assume that the \(r\)-line is genuinely flat against differences across those rows.

### 4.4. Strong divisibility from a genuine complementary cut

Choose a nonexclusive refined \(p\)-prefix \(u\) of \(B\), projected \(r\)-periodic, of size \(rt\). The normalized projection onto those actual columns is \(P_u=H_uH_u^*/d\), where \(H_u\) denotes the character submatrix with columns in \(u\). Its off-diagonal blocks between distinct \(A\) low-\(p^2\) prefixes vanish. This is the standard complementary \(p\)-cut: for rows differing before the third \(p\)-digit the true odd \(p\)-order is \(p^3\) or \(p^4\), so the weighted cyclotomic comparison localizes at any fixed two-digit \(B\) prefix. Inside a single \(A\) such prefix, its pairs lie in the same low-\(p\) row; by Section 4.3 all actual \(B\) \(r\)-cycles in \(u\) have constant phase on that pair. If the pair's low-\(r\) digits differ, summing over those complete \(r\)-cycles gives zero. Therefore \(P_u\) is block diagonal by the full refined prefix \(v\) and low \(r\)-digit \(j\). Every block is an orthogonal projection, with trace
\[
 |A_{v,j}|\,|B_u|/d=|A_{v,j}|/p^2.
\]
It is an integer. Thus \(p^2\mid |A_{v,j}|\) for every cell, and symmetrically in \(B\). Summing over one refined prefix gives \(p^2\mid rt\), so \(p^2r\mid t\) by \(r\mid t\) already.

### 4.5. Cohorts and the exact cardinality

Fix a true opposite difference of odd order \((p^2,r^3)\). Its weighted comparison on a prefix of \(A\) with fixed low \(p=i\) and low two \(r\) digits \((j,k)\), after folding highest two \(p\) digits and highest \(r\) digit, is additive on \((h,L)\). Every \(r\)-line contribution is a multiple of \(r\) in the dyadic cyclotomic ring by Section 4.3, since the opposing difference has the same low \(p\) on both endpoints. A proper \(p^2\)-tube contribution is \(p^2\) times one dyadic root, by Section 4.1, since the difference is within an opposite low-\(p\) row. At most one tube occurs per \((i,h,j,k,L)\) by Section 4.1. Some \(h\) has no proper tube anywhere in this low-\(r\) column \(j\) of the low-\(p\) row \(i\): otherwise all \(h\) would be exclusive to \(j\), contradicting that the row meets at least two columns. Reducing the additive array modulo \(r\) therefore makes every row constant in \(L\). Hence its occupied tube entries are either all \(L\) or none (a dyadic unit times \(p^2\) is invertible modulo \(r\)), and their dyadic phases for this fixed comparison are identical. Two distinct dyadic roots have difference with algebraic norm a power of two, so their difference cannot be divisible by \(r\). This conclusion holds for every true difference at the chosen odd order in the opposite mask.

So each \(p\)-prefix containing tubes has complete cohorts over all \(r\) values of \(L\) in each occupied \(k\) (one high \(y\) per \(L\)). It has no \(r\)-line in such an occupied \(k\), because every lower \(r^3\)-parent there belongs to a proper tube. Its count at that \(k\) is exactly \(p^2r\).

Pick two \(A\)-tubes from one cohort, with distinct \(L\) and identical full \(p\)-representatives. Their odd difference is \(r^2\); their even difference annihilates every \((p^2,r^3)\) edge of \(B\) by the phase result above. By the authentic selector of Section 4.1 they give the genuine, localized weighted pure \(r^2\) comparison on every \(B\) refined \(p\)-prefix \(u\). Choose \(u\) with a proper \(p^2\)-tube; it is exclusive to one low-\(r\) \(j\). Form the nonalignment graph on its cells \((l,k)\). All \(p\) digits \(l\) occur because of that tube; all \(r\) digits \(k\) occur because the localized comparison makes their counts equal modulo 2, and their total \(rt\) is odd. This graph is connected or an occupied-center cross by the earlier graph argument. On a graph edge the odd difference is exactly \((p^2,r^3)\), so the chosen pure \(r^2\) weight is constant on arms or on the whole component.

If connected, exact pure \(r^2\) comparison gives equal ordinary populations in \(k\), namely \(t\), and the tube-cohort \(k\) has exactly \(p^2r\), so \(t=p^2r\). In a cross, any proper \(p^2\)-tube cohort must lie in the center \(k\) (it uses all \(l\)); that center column has count \(p^2r\). Each of the \(r-1\) other \(k\)'s uses only the center \(l\), has no P tubes, and has the same ordinary count \(C\) by dephasing the common arm value in the weighted comparison. With \(p\) available highest-\(p\) digits and \(r^2\) available \(r\)-suffixes, \(C\le pr^2\). Thus
\[
 rt=p^2r+(r-1)C,\qquad
 t=p^2r u,\qquad 1\le u\le (r-1)/p+1/r.
\]
Since the first equality forces \((r-1)\mid(t-p^2)\), it gives \(u\equiv1\pmod{(r-1)/\gcd(p^2,r-1)}\). As \(p<r\le p^2\), the gcd is 1 or \(p\). In the first case the next possible positive value of \(u\) is \(r\), above the bound. In the second, write \(r-1=pk\); then \(u\equiv1\bmod k\) but \(u\le k\), again \(u=1\). This yields \(C=p^2r=t\) in the cross too. It proves the claimed \(d=p^2rt=p^4r^2\) and uniform \(k\) counts in all tube-containing prefixes.

Additional exact consequence, if needed: in the cross equality just obtained, the center mass in its single \((l,k)\) cell is \(pr\) and the other \(l\) rows together contribute \((p-1)pr\) to that \(k\). Dephasing the arms, the center's weighted sum is \(t-(p-1)pr=pr\), its total size. Equality of the triangle bound makes the localized pure \(r^2\) phase constant on the whole prefix for each cohort-pair comparison. Together with connected cases, this permits Fourier selector combinations along the cohort's \(r\) labels, localizing its span to individual \(k\)'s in any opposite tube-containing prefix. No assertion of such constancy on prefixes containing no proper tube.

### 4.6. Further exact consequences: all lines genuine and two \(p^3\)-axis holes

**All the \(r\)-lines can be taken genuinely flat.** Each possible full top plane has one-axis injective phases at the global effective resolution by Section 4.2. Suppose a full plane were \(r\)-active. Its \(p\)-high lines are flat against every opposite difference. Its \(r\)-lines are already flat against all opposite differences *within* a low-\(p\) row, by Section 4.3. Use the \(p\)-high lines to Fourier-select, in their row span, each opposite low-\(p\) row. Compare the selected vectors for two distinct \(r\)-high positions in this full plane. The \(r\)-difference has order \(r\); its even phase is a single overall scalar in the selected opposite row. Orthogonality yields exact ordinary uniform populations across its low-\(r\) columns. This holds for each opposite low-\(p\) row and forces all its coarse populations \(n=pt\), incompatible with its exclusive proper tube prefix of count \(rt>pt\). Thus all full top planes are \(p\)-active and \(r\)-flat globally. All proper \(r\)-lines are globally \(r\)-flat already. Translate the other mask's even coordinate to put one of its marks at zero. The evaluated characters of an \(r\)-line then have the same even phase at every opposite point; copying one mark along the line would leave these evaluations unchanged. This statement concerns equality on the opposite set, not equality of the unmodified raw marks. Section 4.1 permits real flattening of the proper \(p^2\)-tubes. Consequently it is legitimate to use both sets of cycle spans, without treating a merely projected period as a true cycle for ambiguous full planes.

**Pure \(p^3\) does not occur as a difference in either mask.** An opposite nonexclusive prefix has exactly \(rt\) odd points and fixed digit \(l\). The alleged genuine pure \(p^3\) test there would give, in characteristic two, a comparison across all \(l\) with one odd singleton, impossible. Thus for a fixed low \(p\)-digit \(i\), exact \(r\) coordinates of different middle-\(p\) prefixes \(h\) are disjoint. Moreover if any of them contains an \(r\)-line at a full lower \(r^3\) prefix, no other \(h\) of that row may use any point of this parent (otherwise by the cycle one could match its exact \(r\) label).

**\((p^3,r)\) does not occur either.** Suppose \(B\) has such a difference. Its two points are in the same low \(p=i\), different \(h\)'s and share their lower \(r^3\) prefix but differ at the \(r\)-high digit \(y\). They must both be proper \(p^2\)-tube points, since an \(r\)-line would permit a pure \(p^3\) difference by matching that \(r\) coordinate. Their two prefixes are exclusive in a common low-\(r\) column and each has a complete \(P\)-cohort at the same \(r\)-middle digit \(k\). Choose any nonexclusive \(A\) refined \(p\)-prefix \(v\), whose \(l\) is fixed. Compare tubes of these two \(B\) cohorts, always taking a Fourier representative vector localized to \(A_v\) as in Section 4.1, hence within the corresponding tube spans. Their mutual orthogonality on \(A_v\) is genuine. The \(p^3\)-phase is constant on \(A_v\), which fixes the first three \(p\)-digits. Comparing the original pair of tube locations (same \(r\)-third \(L\), different high \(y\)) yields binary pure \(r\) vanishing on \(A_v\). Choosing distinct \(L\)'s in the two cohorts gives binary pure \(r^2\) on the same prefix. Together these imply that the ordinary population on every low-\(r^2\) residue of \(A_v\) is odd. Every low-\(r\) column of this prefix has positive mass divisible by \(p^2r\) and the total is \(p^2r^2\), so each has exactly \(p^2r\) points.

If either \(B\) prefix has a P-cohort at another \(k\), compare one such tube to a tube in the other prefix at the shared \(k\). Their odd \(r\)-order is \(r^3\), so the same selectors give binary pure \(r^3\) on \(A_v\). It then occupies every low-\(r^3\) residue, and since its projected points are \(r\)-lines, each low-\(r\) column would contain at least \(r^3>p^2r\) points. This is impossible. So both \(B\) prefixes have only the shared \(k\) containing P-cohorts and by exact \(k\)-population contain \(R\)-lines at every other \(k\).

Now compare a tube of the first prefix at the shared \(k\) and an \(r\)-line of the other prefix at a different \(k\). They are genuinely orthogonal after selecting the first tube's representative vector supported on \(A_v\) and the second line's representative vector supported on any fixed \(A\) low-\(r\) column \(j\). The latter selector is just the \(r\)-Fourier transform on a globally flat complete line. The intersection for the inner product is exactly \(A_{v,j}\). The \(p^3\)-phase is constant there. The odd \(r\)-order \(r^3\), restricted to a fixed low digit \(j\), is a primitive comparison of order \(r^2\) on its suffix. Its characteristic-two vanishing makes the counts across each \(r\)-third \(L\) equal modulo two for each \(k\). The preceding local binary \(r,r^2\) zeros already make each such \(k\)-population odd, so all \(L\) counts are odd. Again this needs at least \(r^3\) points in the column of size \(p^2r\). Contradiction, proving the asserted absence.

Thus within each low-\(p\) row different refined \(h\)'s never share any lower \(r^3\)-prefix (whether via P or R points). If one of them has a full P-cohort at a given \((j,k)\), every \(L\) in that branch is occupied, so all other \(h\)'s are excluded from that entire \((j,k)\) branch.


### 4.7. Completing the connected small-gap branch

The next steps use only the exact-size constraints above, not any assumption that a partially contracted binary pair has a genuine lift.

**The mixed order \((p^2,r)\) is absent.** For a fixed low-\(p\) row \(i\) of \(A\), define
\[
 f_h(j,k,L)=\#\{a\in A:\ a_p\equiv i+ph\bmod p^2,\ a_r\equiv j+rk+r^2L\bmod r^3\}\pmod 2.
\]
For every realized opposite order \((p^2,r^v)\), \(v\le3\), the genuine weighted zero reduces to an ordinary binary zero. Its cyclotomic comparison in the \(p^2\)-coordinate says that the \(r\)-Fourier coefficient of \(f_h\) at every primitive \(r^v\)-root is identical for all \(h\), separately at each \(i\). Orders \(v=0,2,3\) have already been proved realized in both masks: \(v=0\) by a proper \(p^2\)-tube and \(v=2,3\) by Section 4.2. If \(v=1\) were also realized in \(B\), Fourier inversion on \(C_{r^3}\) over characteristic 2 would give \(f_h=f_{h'}\) for every \(h,h'\) of \(A\). A lower \(r^3\) parent containing a proper \(p^2\)-tube in one prefix consists there of exactly \(p^2\) points, hence \(f_h=1\); every different \(h'\) is absent from this parent by Section 4.6 (the orders \(p^3\) and \(p^3r\) are absent). This contradiction proves \((p^2,r)\) is absent. Apply symmetrically.

**Owner parity.** With just \(v=0,2,3\), the difference \(f_h-f_{h'}\) has Fourier support only at order \(r\), and hence depends only on the low \(r\)-digit \(j\). Its lack of constant mode is not needed here. For every fixed \((i,j)\), the actual supports of different \(h\)'s in its lower \(r^3\) grid are disjoint, again by the two absent orders in Section 4.6. If any \(f_h\) takes value 1 at a parent in that grid, its difference from every other \(f_{h'}\) is the constant 1 throughout that \(j\). There are at least two different \(h'\ne h\) since \(p\ge3\); if \(f_h\) were 0 at another parent, both of those masks would be 1 there, contradicting disjointness. Hence \(f_h\equiv1\) throughout the \(j\), and the *actual* support of every other \(h'\) is empty there, because the owner occupies every lower \(r^3\) parent. Thus each coarse cell \((i,j)\) either has all parity masks zero, or one owner \(h\) that occupies every lower \(r^3\) parent in it and excludes every other \(h\). A column of a proper \(p^2\)-tube in its low-\(p\) row is of the second kind and is owned by that tube's prefix.

**The order \((p^4,r^3)\) is absent.** If it were realized by \(B\), the maximal-zero theorem with sole larger ordinary zero \((p^4,r^4)\) would make \(A\) ordinary at \((p^4,r^3)\). Take a nonexclusive refined prefix \(v=(i,h)\) in \(A\); its \(l\) is fixed and all of its points lie in full projected \(r\)-lines. At any fixed low-\(r\) digits \((j,k)\), localize the ordinary zeros \((p^4,r^3)\) and \((p^4,r^4)\) by fixing the whole lower \(p^3\) prefix \((i,h,l)\). They are every mixed character order on \(C_p\times C_{r^2}\) in the remaining coordinates \(x,(L,y)\). Thus the local \(0/1\) indicator is additive \(U(x)+V(L,y)\), where \(V\) is independent of \(y\) because the projected \(r\)-lines are complete. A \(0/1\) additive array is one-axis; accordingly it is already \(r^2\)-periodic (independent of \(L,y\)) unless it has the form “full \(p\) in some \(L\)'s, empty in the others.”

- If this \(h\) owns \((i,j)\), every \(L\) within the fixed \(k\) is occupied, so the latter one-axis form must be full everywhere, also \(r^2\)-periodic.
- If \((i,j)\) has no owner, every lower parent has an even number of points in this \(v\). The latter one-axis form gives either 0 or \(pr\) points per lower parent; \(pr\) is odd and hence prohibited. Thus it is empty.
- If another \(h\) is owner of \((i,j)\), this \(v\) is empty there.

Therefore every \(A_{v,j}\) is \(r^2\)-periodic for a nonexclusive \(v\). Each mass is also divisible by \(p^2\) by Section 4.4. Each nonzero such cell would have at least \(p^2r^2\) points, which is the entire mass of \(v\), contradicting nonexclusivity. This rules out \((p^4,r^3)\) on \(B\) and on \(A\).

**Final contradiction.** Pick a proper \(p^2\)-tube prefix \(v=(i,h)\) of either mask, exclusive to some low \(r\)-column \(j\). By Section 4.5 it has positive mass \(p^2r\) at every middle \(r\)-digit \(k\). If another low-\(p\) row had any point in column \(j\), choose a point of \(v\) with different \(k\) from that point. Their order would be \((p^4,r^3)\), now impossible. Thus the entire column lies in row \(i\). By owner parity the prefix \(v\) occupies every lower \(r^3\) parent of \(j\), excluding all other \(h\)'s of this row from \(j\). So column \(j\) is exactly the prefix \(v\). Its column mass is \(pn=p^4r\), whereas its prefix mass is \(rt=p^2r^2\); equality would require \(r=p^2\), impossible for distinct primes. This rules out the residual primitive nonperiodic both-connected case for the full small gap.



## 5. Consequence for translational tiling

\begin{corollary}
An odd-cardinality subset of \(C_{2^b}\times C_{p^4}\times C_{r^4}\) is spectral if and only if it tiles that group by translations.
\end{corollary}

\begin{proof}
A projected odd spectrum is ordinary by the theorem. Malikiosis’s Theorem 1.4(1) implies that the projected set tiles the odd group. Adjoining the entire dyadic factor to its tiling complement gives a complement for the actual set.

Conversely, write \(\mathbf 1_{\widetilde A}*\mathbf 1_D=\mathbf 1_G\) for a direct tiling and work modulo \(2\) in the group algebra. Squaring the first factor and convolving with \(\mathbf 1_D\) therefore gives \(\mathbf 1_G\) modulo \(2\), since \(|\widetilde A|\) is odd. By Frobenius, the squared factor is the multiset \(2\widetilde A\). Before reduction all convolution coefficients are nonnegative odd integers and their sum is \(|G|\), so each is exactly one. Thus dilation preserves injectivity and tiling. After \(b\) iterations, the image lies in the even-zero layer and the dilation in the odd group is invertible. A slice of the complement gives a tiling of the projected set in the odd group. The two-prime tile-to-spectrum theorem, due to Łaba and summarized by Malikiosis, gives an odd spectrum; use it with trivial even characters for the original set.
\end{proof}

This treats all odd cardinalities and arbitrary \(b\) at the indicated two exponents. It does not treat even cardinalities, arbitrary cyclic orders, or the real-line conjecture.


## Appendix A. Contracting a projected period


### Statement

Let \(p\) be an odd prime and \(a\ge1\). Let \(H=C_{2^b}\times K\), where \(K\) is finite abelian of odd order coprime to \(p\). Use the ordinary character pairing on \(C_{p^a}\times H\); the coordinates of \(B\) are dual coordinates. Let \(\widetilde A,\widetilde B\) be a genuine spectral pair of odd cardinality \(d>0\). Erasing the \(C_{2^b}\) coordinate is injective on each set by the vanishing-sum argument in Section 1 (a pure dyadic zero would make \(d\) even).

Suppose \(B\), the projection of \(\widetilde B\) onto \(C_{p^a}\times\widehat K\), is invariant under adding \(p^{a-1}\) in the first coordinate. For each old lower \(p\)-prefix \(\beta\bmod p^{a-1}\), choose one highest-digit child \(t_\beta\in\{0,\ldots,p-1\}\), the same for all the \(\widehat K\) labels at that prefix. Retain its points of \(\widetilde B\), with their old \(H\)-labels, and replace \(\beta+p^{a-1}t_\beta\) by \(\beta\). Call the result \(\widetilde B'\). For each \(i\in\{0,\ldots,p-1\}\), take the old \(A\)-slice of points with first coordinate \(z\equiv i\pmod p\), retain all their \(H\)-coordinates, and replace \(z\) by \((z-i)/p\); call this \(\widetilde A_i'\).

**Contraction lemma.** Every \((\widetilde A_i',\widetilde B')\) is a genuine spectral pair on \(C_{p^{a-1}}\times H\), of size \(d/p\). This holds simultaneously for every choice of one common child per prefix, without an operator-norm or density hypothesis. In particular, if the lower odd-modulus parity-erasure theorem applies to these genuine pairs, the original two odd masks form a spectral pair. The symmetric contraction applies to a projected period of \(A\).

Even without a global period, a single prefix \(\beta\) where the projected \(\widehat K\) labels are the same in all the \(p\) children can be **phase-flattened in the original group**: choose one child and copy its original even marks onto the other \(p-1\) children, matched by \(\widehat K\)-label. This preserves the original genuine pair with \(\widetilde A\), and it leaves the projected \(B\) unchanged.

### Local matrices

All non-even characters may be treated as roots in a field \(F\) whose conductor, after deleting the \(p\)-coordinate, is prime to \(p\). For a fixed prefix \(\beta\), index the columns in child \(t\) by their projected \(\widehat K\)-label \(y\). These labels are distinct within each child, and for a prefix under consideration their set \(Y_\beta\) is the same for all \(t\). Write their actual \(H\)-characters as \(u_{\beta,t,y}\).

The column submatrix of the original character matrix for that child has entries
\[
 e_{p^a}\bigl(z(\beta+p^{a-1}t)\bigr)\,u_{\beta,t,y}(x),
 \quad (z,x)\in\widetilde A.
\]
Remove its common \(p\)-coordinate phase by row scalars and call the resulting matrix \(W_t\); its entries are \(u_{\beta,t,y}(x)\). Put \(Q_t=W_tW_t^*\). The original pair implies \(W_t^*W_t=dI\), hence \(Q_t^2=dQ_t\), including empty children. Partition rows by \(z\bmod p\). For two rows in different blocks, the \(p\)-coordinate difference has exact order \(p^a\). The cyclotomic comparison of their genuine inner product fixes, at every \(\beta\), the same coefficient for all \(p\) highest children: the minimal polynomial of a primitive \(p^a\)-root over the remaining conductor field is \(\Phi_{p^a}\), so coefficient equality holds separately for each lower prefix. Consequently the off-block entries of \(Q_t\) are independent of \(t\).

Write \(Q_t=D_t+E\), where \(D_t\) is its block diagonal and \(E\) is common and zero on the diagonal blocks. Set
\[
 S=\sum_{t=0}^{p-1}D_t.
\]
This is the row Gram of *all* the original columns at \(\beta\), after one common row scaling by the inverse phase \(e_{p^a}(z\beta)\). Indeed, for the cross-block entries, summing the common \(E\) entry over the child phases \(\exp(2\pi i (z-z')t/p)\) gives zero. On a diagonal block the phases cancel, so its entries sum to \(S\). Thus \(S^2=dS\), all \(D_t\) are positive semidefinite, and \(S\le dI\).

### The private subspaces and reduction at two

Let \(\operatorname{bd}\) denote block-diagonal extraction, and put \(Z=\operatorname{bd}(E^2)\). The diagonal blocks in \(Q_t^2=dQ_t\) give, simultaneously for all \(t\),
\[
 dD_t-D_t^2=Z.
 \tag{1}
\]
The matrix \(Z\) is positive semidefinite: each diagonal block of \(E^2\) is positive semidefinite. Every \(D_t\) commutes with \(Z\), so preserves its eigenspaces. Fix a positive eigenvalue \(z\) of \(Z\). On its eigenspace, the eigenvalues of each \(D_t\) are the two roots of \(x(d-x)=z\). If one \(D_t\) has an eigenvalue \(\lambda\ge d/2\), all these operators are at least \(d-\lambda>0\) on this eigenspace. On a unit eigenvector for \(\lambda\), the sum is at least
\[
 \lambda+(p-1)(d-\lambda)
 =d+(p-2)(d-\lambda)>d,
\]
contrary to \(S\le dI\). All \(D_t\) are thus the same lower root scalar on this eigenspace. Since \(S^2=dS\) and this scalar is positive, it must be \(d/p\). Let \(P_{\rm act}\) be the orthogonal projection onto the sum of the positive eigenspaces of \(Z\). On \(\ker Z\), (1) says that \(D_t/d\) is an orthogonal projection \(P_t\). Extend \(P_t\) by zero on the active subspace. The \(P_t\) are pairwise orthogonal there: for a vector in \(\operatorname{ran}P_t\), the bound \(\sum P_t\le I\) leaves zero norm contribution from all other \(P_u\). Hence
\[
 D_t=(d/p)P_{\rm act}+dP_t,\qquad
 P_{\rm act}=(p/d)^2D_0D_1,\qquad
 P_t=D_t/d-P_{\rm act}/p.
 \tag{2}
\]
This includes the degenerate cases \(\ker Z=0\) or \(Z=0\); if all matrices have dimension zero there is nothing to prove. Only ordinary odd integers appear as denominators.

Let \(R\) be the cyclotomic integer ring containing the entries of all \(W_t\), localized at the odd integers, and reduce at a prime above \(2\) to a field of characteristic \(2\). Complex conjugation on entries in \(W_t^*\) is applied before reduction; no involution on the chosen residue field is required. The dyadic roots and their inverses all reduce to \(1\). Since the projected \(Y_\beta\) labels are identical at every \(t\), the stripped \(W_t\), their conjugate transposes, and their \(D_t\) reduce to the same matrices in their respective dimensions. By (2) the \(P_t\) lie over \(R\) and reduce to the same idempotent. Two of them are orthogonal, so the common reduction is both idempotent and square-zero, hence zero. In particular \(\det(I-P_t)\) is congruent to 1 at this prime and is nonzero. The identity \(P_t(I-P_t)=0\) now implies \(P_t=0\) over the characteristic-zero fraction field. This avoids any inference of zero rank merely from a trace modulo 2.

We have proved \(D_t=(d/p)P_{\rm act}\) for all \(t\), hence the **entire** \(Q_t\) is independent of the child.

### Contracting and flattening

Fix an old \(A\)-slice \(z\bmod p=i\). For two of its rows, the \(p\)-phase from \(\beta+p^{a-1}t\) on their difference is \(e_{p^{a-1}}((z-z')\beta/p)\), independent of \(t\). The inner sum of all the \(H\)-phases at each child is the corresponding entry of \(Q_t\) and hence is constant in \(t\). The old row Gram on this slice is exactly \(p\) times the reduced row Gram after any common-child selection at each \(\beta\). It is \(dI\), so the reduced Gram is \((d/p)I\). The reduced \(B'\) has \(d/p\) distinct columns by the projected period, and each slice has at most that many rows. The \(p\) slices sum to \(d\), so every slice has that size and is genuinely square and spectral. Injectivity is also clear from the digit map on a fixed slice and the matching other labels at each reduced column.

If each lower genuine pair retains its projected pairing after even erasure, recover the original ordinary row Gram: within an old slice multiply by \(p\); across slices, the complete projected \(p\)-cycle cancels in the ordinary inner product. Nothing requires the selected children to be the same in different prefixes.

For the local flattening operation, replace \(u_{\beta,t,y}\) by \(u_{\beta,t_0,y}\) throughout one prefix, varying only the even part. The new stripped child Grams all equal old \(Q_{t_0}\). The sum weighted by the original \(p\)-child row phases therefore has the same block diagonal \(pD_{t_0}=S\), with all off-block terms canceled. This reproduces exactly the prefix contribution to the old full row Gram. The new projected labels stay distinct, so the whole modified marked pair is spectral. No other prefixes are involved.



## Appendix B. The maximal-order lemma


### Statement

Let \(p,r\) be distinct odd primes, let \(a,c\ge1\), and let the finite cyclic product be \(C_{2^b}\times C_{p^a}\times C_{r^c}\), \(b\ge0\). A genuine spectral pair \(\widetilde A,\widetilde B\) of odd size \(d\) projects injectively to odd masks \(A,B\); write \(f,g\) for the even labels of the projected points. The *odd order* of a difference is the two-coordinate order tuple \((p^i,r^j)\). The *even order* is \(2^s\), allowing \(s=0\). Ordinary mask zeros are complex, at every primitive character with the given odd orders.

**Maximal-order lemma.** Fix a genuine difference of \(\widetilde B\) of odd order \((p^i,r^j)\) with \(0\le i\le a\), \(0\le j\le c\), \((i,j)\ne(0,0)\). If \(A\) has ordinary zeros at every strictly larger order in the product partial order (that is, at every \((p^u,r^v)\) for \(u\ge i,v\ge j,(u,v)\ne(i,j)\)), then \(A\) has an ordinary zero at \((p^i,r^j)\). This statement is symmetric under swapping the masks. The higher orders are zeros of the ordinary mask by hypothesis; it is *not* necessary to assume that genuine differences at any of them exist, or to posit any relation between their even marks.

In particular: (i) all full odd-order comparisons \((p^a,r^c)\) survive erasure unconditionally, at all exponents and all \(b\); (ii) for any pair whose odd difference order set on the \(B\) side is an upper ideal in the nonzero order grid, genuine phase erasure preserves the entire pair, by descending induction; (iii) on a single axis tail (e.g. \((p^a,r^v)\) for \(v\ge v_0\)), the same induction proves all mixed tests if that entire tail is realized. Any maximal bad realized order must have a strictly larger *unrealized* odd order where the ordinary \(A\)-mask is nonzero. This is a constraint on where a counterexample can live, not elimination of unrealized-order holes.

### Localized comparisons

A collision after erasing the even coordinate would produce a vanishing sum of \(d\) dyadic roots with identical positive multiplicity convention. Divisibility of the integer mask by \(\Phi_{2^t}\) for a nontrivial \(2^t\)-order difference would give \(2\mid d\). Thus the projections are injective.

We can ignore \(s=0\), when the given genuine comparison is already ordinary. Let \(\eta_e=e^{2\pi i/2^e}\) for \(e\ge1\). Genuine orthogonality at odd order \((p^u,r^v)\) and even order \(2^e\) says the \(A\)-mask weighted by \(\eta_e^{f(x)}\) vanishes at all primitive \(p^u\)- and \(r^v\)-coordinates. An odd multiplier on the even exponent can be removed by a cyclotomic automorphism fixing the odd fields; the odd primitive choices can then vary independently.

Fix \(p\)- and \(r\)-prefixes of lengths \(i-1\) and \(j-1\). Write the original odd coordinates in this piece as \(\alpha+p^{i-1}x,\beta+r^{j-1}y\), with \(x\in C_{p^I},y\in C_{r^J}\), \(I=a-i+1\), \(J=c-j+1\). A comparison at \((p^u,r^v)\), \(u\ge i,v\ge j\), becomes a separate local zero at \((p^{u-i+1},r^{v-j+1})\) in *each* fixed prefix. For example,
\[
 \zeta_{p^u}^{z(\alpha+p^{i-1}x)}
 =\zeta_{p^u}^{z\alpha}\zeta_{p^{u-i+1}}^{zx},
\]
and the powers of \(\zeta_{p^u}\) of exponents \(0,\ldots,p^{i-1}-1\) are an independent basis over the smaller \(p\)-field with the entire other cyclotomic factors adjoined. The primitive multiplier \(z\) permutes these exponents modulo \(p^{i-1}\) and contributes only units from the smaller field. The analogous \(r\)-basis is independent jointly, by coprimality of the conductors. The same localization works for unweighted zeros (remove the dyadic field). At the target \((i,j)\), a local comparison is just additivity of the folded \(p\)-by-\(r\) coefficient table \(T_{\lambda,\mu}\) after summing over \(x\equiv\lambda\pmod p,y\equiv\mu\pmod r\): the two prime cyclotomic coefficient spaces are quotients by the all-ones vector, so the tensor kernel is \(U_\lambda+V_\mu\). The conclusion holds over the relevant dyadic field and, in characteristic two, by Fourier inversion on the product of the two odd groups.

We use three elementary facts.

**Fact A (spectral support in a local rectangle).** If a function \(P\) on \(C_{p^I}\times C_{r^J}\) vanishes at every mixed order except possibly \((p,r)\), then
\[
 P(x,y)=U(x)+V(y)+W(x\bmod p,y\bmod r).
 \tag{1}
\]
In particular, if it vanishes at *all* mixed orders then take \(W=0\). This is finite Fourier inversion: the pure modes are the two one-axis terms, and the remaining possible mixed modes factor through both low digits. The proof works in characteristic 2, since the group order is odd and its Fourier matrix is invertible over the algebraic closure. The resulting decomposition can be taken in the base field. For example, use the marginal averages to recover the pure modes, then subtract them and note that the remainder is constant on the stated cosets. This avoids relying on an algebraic-closure decomposition with unverified base field coefficients.

**Fact B (dyadic coefficient classes).** In a weighted comparison at dyadic order \(2^e\), the two odd conductors are coprime to \(2^e\). The basis \(1,\eta_e,\ldots,\eta_e^{\,2^{e-1}-1}\) over the odd cyclotomic field is independent. For each label residue \(z\bmod 2^{e-1}\), the difference of the two unweighted odd Fourier sums from labels \(z\) and \(z+2^{e-1}\pmod{2^e}\) is therefore zero. Reducing these equalities modulo 2 shows ordinary binary Fourier vanishing for each residue mask modulo \(2^h\) whenever \(h\le e-1\). This applies separately in a fixed localized prefix: first localize over the dyadic field, then split the dyadic basis. The mod-2 reduction of cyclotomic integers in the odd fields is legitimate at *every* primitive odd root, by the monic polynomial division or the universal reduction map; the primitive-order comparison remains separable because all odd conductors are odd. Likewise an entire weighted comparison gives an ordinary binary zero for the unpartitioned mask by reducing the dyadic roots to one.

**Fact C (two odd antipodal blocks).** Suppose two sets of odd size \(L\) have all labels fixed, respectively, at residues \(m\) and \(m+2^{s-1}\pmod{2^s}\). If the sum of their two weighted dyadic root sums at dyadic order \(2^t\) is zero, then \(t=s\). If \(t<s\), all terms coincide and the sum is nonzero. If \(t>s\), antipodal coefficient cancellation stays within each residue class modulo \(2^s\); the two sets have distinct such residues. A vanishing sum within either class would need an even number of terms. This contradicts odd \(L\). The case \(t=0\) means all terms are one.

### Mixed target: proof

Assume \(i,j\ge1\). Let \(2^s\) be the even order of the tested difference, so \(s\ge1\) in the nonautomatic case. Suppose that the target ordinary zero fails. By localization there is a fixed prefix where the folded ordinary table of \(P=\mathbf1_A\) is not additive. Fix it. All the strict upper comparisons in the theorem, localized here, give every ordinary mixed zero except the target \((p,r)\); hence (1) applies over the rationals. Let
\[
 L=p^{I-1}r^{J-1}
\]
be the size of each low-digit block in this prefix (its possible entire suffix). It is odd.

**1. The failed prefix consists of full and empty blocks.**
If \(U\) varies within a low \(p\)-class and \(V\) varies within a low \(r\)-class, the corresponding block of \(P\) has an additive \(2\)-by-\(2\) array with both axes nonconstant. This is impossible for values in \(\{0,1\}\): a nonzero row difference is necessarily \(1\) or \(-1\), which forces both rows constant. Suppose now \(U\) varies in some low \(p\)-class. Then all \(V\) are constant inside their respective low \(r\)-classes. Any low \(p\)-class where \(U\) varies has the same integer folded count in every low \(r\)-class: \(U\) has range exactly one there, and the additive shift is uniquely determined by the requirement that its two extremes be 0 and 1. Every other row of folded blocks consists of full or empty blocks, with counts \(L\) or 0. The target's genuine comparison gives additivity of the folded counts modulo two. One constant row makes every row constant modulo two, so the full/empty rows are constant over the integers too. This would make the ordinary table additive, contrary to choice of prefix. The analogous argument excludes variation of \(V\) inside any low class. Therefore \(P\) is constant on every block. Since \(L\) is odd, the folded occupancy pattern \(S\in\{0,1\}^{p\times r}\) is additive modulo two. Its complex failure means it is not one-axis. Thus both binary functions vary: there are nontrivial partitions \(I_0,I_1\) and \(J_0,J_1\) with support
\[
 (I_0\times J_1)\ \cup\ (I_1\times J_0).
 \tag{2}
\]
In particular every low row and every low column has a block of zeros.

**2. The filled reciprocal grid supplies every higher weighted witness.**
Inside the failed prefix, the full blocks of (2) realize among \(A\)-differences every nontrivial odd order \((p^u,r^v)\) with \(0\le u\le I,\ 0\le v\le J\). For \(u<I,v<J\), use one complete suffix block. For \(u=I,v<J\), use two occupied blocks with different low \(p\)-digits and the same low \(r\)-digit; such a pair exists because one of the two \(p\)-classes in (2) has at least two cells (since \(p\ge3\)). The complete suffixes allow any order \(0\le v<J\). Use the symmetric argument for \(u<I,v=J\). To get both maximum orders choose opposite rectangles. In original \(p,r\) coordinates the prefixes are fixed, so these orders are exactly those written, not multiplied by the prefix moduli. Each is a true odd order of an \(A\)-difference with some actual even mark, hence gives a binary zero of \(B\) at that order. Thus all nontrivial Fourier modes of the binary population array of \(B\) on low residues modulo \(p^I,r^J\) vanish. That array is constant; since \(d\) and \(p^I r^J\) are odd its constant is 1. In particular it occupies every cell.

In particular the projection of \(B\) to these two reciprocal low coordinates is the full \(C_{p^I}\times C_{r^J}\). Let \(w,w'\) denote the odd projections of the originally tested pair. For a fixed strict upper order \((p^u,r^v)\), construct one intermediate projected \(B\)-point with both differences, to \(w\) and to \(w'\), of that odd order. In the \(p\) coordinate, if \(u>i\), the two original points agree through digit \(a-u\) inclusive, because their first varying digit is \(a-i>a-u\). Keep the common strictly lower digits and choose a different digit at \(a-u\). If \(u=i\), keep the common lower digits and choose a third digit at \(a-i\) distinct from each endpoint's (possible since \(p\ge3\)). Choose the \(r\) digits analogously. All these digits are within the fully occupied reciprocal grid. Therefore the corresponding intermediate genuine \(B\)-point exists, and its differences to the original endpoints have the desired two-coordinate order. The sum, with appropriate signs, of the two even differences is the original even difference of order \(2^s\). At least one of the two has even order \(2^e\) with \(e\ge s\), since otherwise their sum lies in the strict subgroup of elements of order at most \(2^{s-1}\). So the needed weighted comparison exists at each strict higher order.

**3. The marks are constant in each occupied block, at resolution \(2^s\).**
Use Fact B with \(h=s-1\) in every upper weighted comparison and in the target weighted comparison. For every residue \(z\bmod 2^{s-1}\), its binary indicator now has *all* local mixed Fourier zeros. By Fact A it is \(U_z(x)+V_z(y)\) in characteristic two. The zero blocks from (2) show it is constant within each low-digit block: each low row has a zero block, forcing \(U_z\) constant on that row's whole \(p\)-suffix; each low column similarly forces \(V_z\) constant on that column's \(r\)-suffix. Moreover any two opposite occupied cells in (2) have the same indicator value, because the other two cells in their \(2\)-by-\(2\) grid are zero and the indicator is additive. This equality connects all occupied cells through the opposite rectangle. Consequently all labels in this prefix lie in a *single* residue modulo \(2^{s-1}\).

Now consider the two residue masks refining this common residue modulo \(2^s\). For a strict upper witness with \(e>s\), Fact B applies directly to each finer residue. For a strict upper witness with \(e=s\), its local weighted comparison is, up to a single overall phase, the Fourier sum of the first finer mask minus the second. The ordinary upper zero is the sum of the same two Fourier sums. Over characteristic zero, adding and subtracting implies each is zero; hence each gives a binary zero. Therefore the two finer indicators each satisfy the hypotheses of Fact A for all mixed orders except possibly \((p,r)\). Missing blocks in every low row/column once again make \(U,V\) in (1) constant on the respective suffixes (the low term \(W\) is constant within each missing block). Each indicator is therefore constant on each block. Every occupied block has a single mark modulo \(2^s\).

The target weighted folded table is additive over the dyadic field. In a \(2\)-by-\(2\) subgrid with two opposite occupied cells of (2), their two weights must sum to zero. The fixed weight of an occupied block is \(L\) times its single dyadic root, so the two mark residues are antipodal. Fix one such pair of occupied blocks for the next step.

**4. A single dyadic order contradicts the filled reciprocal grid.**
For any genuine \(B\)-difference of the target odd order, let its even order be \(2^t\). The same prefix's weighted table is additive. On the two opposite blocks just fixed, the two weighted sums must again cancel. Fact C (using the odd block size \(L\)) gives \(t=s\). This conclusion applies to every difference of this odd order, independently of which one originally supplied the test.

Fix any \(B\) lower prefix of lengths \(I-1=a-i\) and \(J-1=c-j\). Its next-digit subgrid has all \(p r\) cells occupied. In this prefix any pair with both next digits different has precisely the target odd order. Partition them by the \(2\)-adic bit of the even labels at place \(b-s\) (start counting bits at zero). An even difference of order \(2^s\) has valuation exactly \(b-s\), so both points have identical lower bits and opposite bit at this place. Hence each bit class has no two points in cells differing in both coordinates. Any such cell family is contained in a row or a column: if there are two cells in the same row with different columns, any point outside that row misses one; if a row never has two cells, the columns must all be the same. Two such lines cannot cover the full \(p\)-by-\(r\) grid with \(p,r\ge3\). Contradiction.

### A pure target

It suffices to treat \((p^i,1)\), \(i\ge1\). Localize only at a fixed \(p\)-prefix of length \(i-1\), keeping the entire \(r\) coordinate. This is the same basis argument used above with no \(r\)-restriction. Here \(I=a-i+1\). All local mixed Fourier modes vanish by the upper ordinary zeros, as do the pure \(p\)-modes of order \(p^u\) for \(u\ge2\). Thus the local \(0/1\) indicator has the form
\[
 P(x,y)=U(x\bmod p)+V(y)
\]
over the rationals. A \(0/1\) additive array cannot vary in both coordinates. If it depends on \(y\) only, the target coefficient vanishes on this prefix. Otherwise a nonconstant \(U\) would give folded pure-\(p\) coefficients 0 and \(p^{I-1}r^c\) according to the child's value of \(P\). These are different modulo two. But the genuine target comparison, after reducing the dyadic phase to 1, makes all \(p\) local folded coefficients equal modulo two, contradicting the two values. Thus every prefix contributes zero. The symmetric argument treats \((1,r^j)\).




### AI usage

OpenAI Dot helped derive the arguments and edit the exposition. Separate Astra 6.3 Max agents developed the case analysis and independently checked the projection, connected cases, and binary rank proof. The proofs here are written mathematics, not a Lean formalization.

## References

- B. Fuglede, [Commuting self-adjoint partial differential operators and a group theoretic problem](https://doi.org/10.1016/0022-1236(74)90072-X), J. Funct. Anal. 16 (1974), 101–121.
- R. Malikiosis, [On the structure of spectral and tiling subsets of cyclic groups](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/on-the-structure-of-spectral-and-tiling-subsets-of-cyclic-groups/C88B90F8C33116A63C5261E8B6289FBE), Forum Math. Sigma 10 (2022), e23.
- A. Uyar, [Fuglede’s conjecture on cyclic groups of orders \(p^n m\) and \(p^nq^a m\)](https://www.aliuyar.dev/math/fuglede-cyclic-groups-pnm-lean4/), 2026, Lemmas 1 and 4–6 for the unused-prime and projection comparisons.
- A. Kravatskiy, [Removing the even factor of a cyclic spectral pair](https://github.com/alexlegeartis/MathNotSlop/tree/dfdd8f3add529e7399bdeb0bd4922be514c115d5/results/group-theory/fuglede-even-factor-projection), MathNotSlop, 2026, quartic-by-cubic proofs and Appendix A.
