# MC-filling relabelings of Fabian's broom families (2015)

Posted by Alexey Kravatskiy

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/). 16 December 2026.

## Original Question

A family of subsets of $[0,1]$ is MC-filling if, for every countable partition, some set in the family meets parts whose union has outer measure above a fixed positive threshold. Fabian starts with three families of sets drawn from nested intervals. He calls the sets brooms and shows that none of the three families is MC-filling with its original interval labels.

In [Question 2, p. 99, of *On coincidence of Pettis and McShane integrability*](https://dml.cz/bitstream/handle/10338.dmlcz/144214/CzechMathJ_65-2015-1_4.pdf#page=18), Marián Fabian (2015) singles out the three broom families of Examples 13–15:

> Does there exist a Lebesgue injection \(\phi:[0,1]\to[0,1]\) such that the family \(\{\phi^{-1}(B):B\in\mathcal B\}\), where \(\mathcal B\) is from Example 13, 14, or 15, would be MC-filling?

Here a **Lebesgue injection** means that each point preimage is Lebesgue null. It does not require \(\phi\) to be measurable. Write \(\lambda^*\) for Lebesgue outer measure. A family \(\mathcal F\) of subsets of \([0,1]\) is **MC-filling** if some \(0<\varepsilon<1\) has the following property: for every countable partition \([0,1]=\bigsqcup_{i\ge1} A_i\), with the \(A_i\) not assumed measurable, some \(F\in\mathcal F\) satisfies
\[
 \lambda^*\!\left(\bigcup_{i:\,A_i\cap F\ne\varnothing} A_i\right)>\varepsilon.
\]

**Theorem.** There is a single one-to-one map \(\phi:[0,1]\to[0,1]\) that works for all three of Fabian's families and every \(0<\varepsilon<1\). The witnessing broom \(B\) can always be taken finite. No continuum hypothesis is required. This answers Question 2, not the general Eberlein question (Question 1).

## Proof

**A graph construction.** Let \(T\) be a nonempty Polish space without isolated points, and write \(\mathfrak c=2^{\aleph_0}\). There is a bijection \(\phi:[0,1]\to T\) with the following property. For each Borel relation \(M\subseteq[0,1]\times T\) such that
\[
 \lambda(M_t)<1\quad\text{for }\mathfrak c\text{ many }t\in T,
 \qquad M_t=\{x\in[0,1]:(x,t)\in M\},
 \tag{1}
\]
the graph of \(\phi\) is not contained in \(M\).

Indeed, there are at most \(\mathfrak c\) Borel relations on this product. List those satisfying (1) in at most \(\mathfrak c\) stages and enumerate the source and target in \(\mathfrak c\) stages. At a stage \(\alpha<\mathfrak c\), fewer than \(\mathfrak c\) first or second coordinates have been used, since only finitely many pairs were added at each earlier stage. For the current relation choose an unused \(t\) satisfying (1), and choose an unused \(x\notin M_t\). The latter choice is possible because a Borel set of positive Lebesgue measure has cardinality \(\mathfrak c\). Add \((x,t)\) and then include the current points of the source and target enumerations if they are still unmatched, pairing each with an unused point on the other side. At limit stages take the union. Both enumerations have been exhausted at the end, and every listed relation has been escaped. A comeager subset of \(T\) has cardinality \(\mathfrak c\), so in (1) it suffices to have \(\lambda(M_t)<1\) on a comeager target set.

**The local property of the three families.** Remove \(0,1\) and all endpoints of the cells of all three interval trees in Fabian's examples. The common remaining set \(T\) is a dense \(G_\delta\) subset of \([0,1]\) with no isolated points, and is Polish in its relative topology. In each tree the cells restrict to nonempty clopen subsets of \(T\). The unique cells containing any \(t\in T\) shrink to \(t\) in diameter, since at depth \(d\) the cell lengths are \(1/d!\) in Example 13, \(2^{-d}\) in Example 14, and at most \(2^{-d}\) in Example 15.

Fix one of the three families. Suppose \(U_1,\ldots,U_m\) are subsets of \(T\) all dense in some common nonempty open subset \(V\) of \(T\). There is a finite broom \(B\subset V\) meeting all of them. Choose a handle \(h\) of depth at least \(m\) with \(T_h\cap T\subset V\), using the shrinking cells at a point of \(V\). In Example 13, a handle of depth \(d\) has \(d+1\) immediate children; in Example 15 it has countably many. In either case use \(m\) distinct children and pick from \(U_j\) in the child assigned to \(j\). All these intersections are nonempty by density. The resulting set has at most one point in each child and is a broom. In Example 14 the defining rule is merely that the broom lie in \(T_h\) and have at most \(d\) points. Choosing one point from each \(U_j\cap T_h\) therefore works here as well.

**Applying the graph construction.** Take its bijection \(\phi:[0,1]\to T\). Fix a partition \((A_i)_{i\ge1}\), one of the three families \(\mathcal B\), and \(0<\varepsilon<1\). Suppose that every finite \(B\in\mathcal B\) hits, under \(\phi^{-1}\), parts with union of outer measure at most \(\varepsilon\). Choose a Borel hull \(H_i\supseteq A_i\) with \(\lambda(H_i)=\lambda^*(A_i)\) for each \(i\). Then for every finite set \(J\) of indices,
\[
 \lambda\!\left(\bigcup_{i\in J}H_i\right)=\lambda^*\!\left(\bigcup_{i\in J}A_i\right).
 \tag{2}
\]
To see this, take a Borel hull \(H\) of the union on the right. Since \(A_i\subseteq H_i\cap H\), minimality of the measure of \(H_i\) gives \(\lambda(H_i\setminus H)=0\) for each \(i\in J\). The reverse inequality follows by inclusion.

Let \(C_i=\overline{\phi(A_i)}^{\,T}\) and \(M=\bigcup_{i\ge1}H_i\times C_i\). This is a Borel relation containing the graph of \(\phi\). Off the meager set \(\bigcup_i \partial_T C_i\), membership in \(C_i\) implies membership in its interior. Fix such a \(t\) and any finite \(J\subseteq\{i:t\in C_i\}\). For \(J\ne\varnothing\), each \(\phi(A_i)\), \(i\in J\), is dense in the common open neighborhood \(\bigcap_{i\in J}\operatorname{int}_T C_i\) of \(t\). The local property gives a finite \(B\in\mathcal B\) meeting all these image sets. Hence \(\phi^{-1}(B)\) hits every \(A_i\), \(i\in J\), so (2) and the assumed bound give \(\lambda(\bigcup_{i\in J}H_i)\le\varepsilon\). The bound is also immediate for \(J=\varnothing\).

Since the section \(M_t\) is the union of the countably many \(H_i\) with \(t\in C_i\), continuity from below gives \(\lambda(M_t)\le\varepsilon\). Thus (1) holds on a comeager target set. This contradicts containment of the graph. The chosen bijection did not depend on the partition, the family, or \(\varepsilon\).

**Consequence for integration.** For each of the three families, put \(K_{\mathcal B}=\{\mathbf1_B:B\in\mathcal B\}\), with the product topology, and \(f(x)(\mathbf1_B)=\mathbf1_B(\phi(x))\). This is a bounded \(C(K_{\mathcal B})\)-valued map. It is scalarly null: for a finite signed Radon measure \(\rho\) on \(K_{\mathcal B}\), only countably many target coordinates have \(|\rho|(\{\mathbf1_B:t\in B\})>0\). To verify this, cover \(K_{\mathcal B}\) by the countably many closed classes of brooms with a fixed admissible handle. In Examples 13 and 15, within one handle and one child the coordinate events are disjoint, so only countably many can have positive measure. In Example 14, any finite collection of coordinate events restricted to a handle of depth \(d\) has total measure at most \(d\,|\rho|(K_{\mathcal B})\); this again gives countability. The fibers of \(\phi\) being singletons or empty, every scalar evaluation of \(f\) thus vanishes almost everywhere. Its Pettis integral is zero. The MC-filling property above and Fabian's Proposition 6(ii) show that \(f\) is not McShane integrable.

## Related Work

Fabian's [Examples 13–15, pp. 96–99](https://dml.cz/bitstream/handle/10338.dmlcz/144214/CzechMathJ_65-2015-1_4.pdf#page=16) give the families, including their failure to be MC-filling with the original interval labeling. His Example 16 treats a different ordinal-grid family and gives a filling relabeling under CH. It does not decide Question 2.

[Avilés, Plebanek, and Rodríguez (2010), Lemma 3.1, Theorem 3.5 and the paragraph following its proof](https://arxiv.org/pdf/1001.4896v2#page=9) give a measurable-cover criterion and construct MC-filling families in ZFC by introducing disjoint labeling classes, each of full outer measure, and selecting at most one representative per class. Those labeling maps do not have null fibers. The argument here instead covers the graph of a bad partition by a Borel relation and uses an injective relabeling.

[Kharazishvili and Kirtadze (2004), Theorem 3](https://www.heldermann-verlag.de/gmj/gmj11/gmj11042.pdf#page=5) is a related large-graph construction using Bernstein fibers, not injective relabelings or broom families. [Bartoszewicz, Filipczak, Głab, and Komisarski (2026), Theorems 9–10](https://doi.org/10.1007/s13398-026-01892-8) use Bernstein decompositions in questions about scalar composition, rather than countable partitions of vector integration tags. A search of indexed work from 2025 through 16 December 2026, including arXiv, Hexagon and relevant public repositories, did not locate an earlier result for these three relabelings. No priority claim is made.

## AI Usage

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the argument and drafted the note. No Lean formalization is claimed.

## AI Reviewers

A separate OpenAI Dot review checked the Borel graph construction, the cardinal recursion, and the tree and section arguments.
