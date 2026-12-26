# Proof

Let \(I\) be uncountable and \(X=\Sigma(\mathbb R^I)\) be the subspace of countably supported functions with its coordinatewise topology. If \(A,B\subset X\) are disjoint closed sets and \(B\) bounded, then \(0\notin\overline{A-B}\).

Indeed, otherwise choose \(a_n\in A,b_n\in B\) with discrepancy less than \(1/n\) on a growing finite coordinate set \(F_n\). After each choice enumerate \(S_n=\operatorname{supp}(a_n)\cup\operatorname{supp}(b_n)\); define \(F_{n+1}\) to include \(F_n\) and the first \(n\) entries of every list \(S_j\) with \(j\le n\). Thus every coordinate in the countable union \(J=\bigcup_n S_n\) eventually enters \(F_n\) permanently, and \(a_n-b_n\to0\) coordinatewise. Boundedness gives a coordinatewise convergent subsequence of \(b_n\) by diagonal extraction on \(J\). The limit \(x\) vanishes outside \(J\), hence belongs to \(X\). The same subsequence of \(a_n\) converges to \(x\), contradicting closedness and disjointness.

For convex sets, some finite coordinate projection of \(A-B\) is bounded away from zero. The Euclidean nearest point \(c\) of its closed convex closure satisfies \(c\cdot z\ge\|c\|^2>0\) there. The corresponding finite-coordinate functional strongly separates \(A,B\). Conversely, a missing closure point prevents separation from its singleton. Hence among bounded convex subsets of \(X\), the separation property is equivalent to closedness.

Take \(B=X\cap[-1,1]^I\). It is bounded closed and convex. Every continuous linear functional on \(X\) uses only finitely many coordinates, since the unrestricted vectors in a basic zero-neighborhood must be annihilated. Thus the original topology is the weak topology. The image of \(B\) under \(X\hookrightarrow\mathbb R^I\) is dense in the full cube, but omits the all-ones vector \(e\). If \(B\) were compact, that image would be closed in the Hausdorff full product. Consequently \(B\) has separation but is not weakly compact, refuting the first conjecture. The image under the continuous linear inclusion cannot be separated from \(\{e\}\), refuting the second question.

For original definitions, chronology and scope, see the [PDF](note.pdf).
