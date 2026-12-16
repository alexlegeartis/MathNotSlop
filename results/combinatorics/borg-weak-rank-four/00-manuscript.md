# The weak four-uniform case of Borg’s conjecture

## Abstract

Let \(\mathcal H\) be a finite hereditary family whose maximal members have at least eight elements. We prove that the fourth level of \(\mathcal H\) has a largest noncentred intersecting subfamily with a two-point transversal. No compression hypothesis is needed. The proof compares a competitor directly with two-covered families in the same host. For covering number three, the supported three-point transversals determine the case split. Exterior ranks pay for members omitted by pair completion, and complementary-pair counts handle the remaining small host configurations. The finite steps use exact arithmetic; their algorithms and certificate data are stated separately.

## 1. Statement

A **hereditary family** is a finite family \(\mathcal H\) closed under taking subsets. Its maximal members are its **facets**. Write \(\mu(\mathcal H)\) for the minimum facet size and \(\mathcal H^{(r)}\) for its \(r\)-element members. Call a set **supported** if it belongs to \(\mathcal H\). A **transversal** of a family meets every member of that family; its minimum cardinality is the covering number \(\tau\). A nonempty intersecting family is **noncentred** if its members do not all have a common point.

**Theorem 1.** Suppose \(\mu(\mathcal H)\ge8\). For every noncentred intersecting \(\mathcal F\subseteq\mathcal H^{(4)}\), there is a noncentred intersecting \(\mathcal F'\subseteq\mathcal H^{(4)}\) with \(\tau(\mathcal F')=2\) and \(|\mathcal F'|\ge|\mathcal F|\).

This is [Borg’s Conjecture 2.2](https://staff.um.edu.mt/peter.borg/publications/comp%20her%20fam%20revised.pdf#page=6) at \(r=4\). It does not claim that a maximizer can always be taken in the particular form in Conjecture 2.4. It concerns the largest *noncentred* families, not comparison with full stars.

Replace \(\mathcal F\) by an inclusion-maximal intersecting family of host four-faces containing it. The extension remains noncentred. An edge is a transversal, so \(2\le\tau(\mathcal F)\le4\). If \(\tau(\mathcal F)=2\), take \(\mathcal F'=\mathcal F\). Sections 3–4 address the other cases. The stronger comparison for the maximal extension implies the claimed comparison for the original family.

## 2. Comparisons in the same host

For a supported set \(Y\) of size two, three, or four, and a point \(x\notin Y\), define
\[
K(x,Y)=\{A\in\mathcal H^{(4)}:Y\subseteq A\}
       \cup\{A\in\mathcal H^{(4)}:x\in A,\ A\cap Y\ne\varnothing\}.
\]
It is intersecting and covered by \(\{x,y\}\) for each \(y\in Y\). It is noncentred if \(Y\) has at least two points \(y\) for which \(\{x,y\}\) is supported: the full four-face star of a supported pair has intersection exactly that pair (extend it to a facet), and some extension of \(Y\) avoids \(x\). The latter is automatic for \(Y\) of size at most four because every containing facet has at least eight elements. For \(|Y|=4\), write \(M(x,Y)=K(x,Y)\). The majority on a triple \(C\) consists of all four-faces using at least two points of \(C\); it is \(K(x,C\setminus\{x\})\) for \(x\in C\), and is noncentred as soon as all three pairs of \(C\) are supported.

**Lemma 2.1 (facet comparisons).** A facet of size \(n\ge8\) supports an \(M(x,Y)\) with
\[
1+\binom{n-1}{3}-\binom{n-5}{3}
\]
members on that facet. This is 35, 53, and 75 for \(n=8,9,10\), respectively. Any two distinct eight-facets overlapping in at least two points support an \(M(x,Y)\) with at least 49 members.

For the last assertion let the common size be \(s\), take \(x\) common, and choose \(Y\) in one facet with \(t=\min(4,s-1)\) further common points. The increment from the second facet is
\[
\binom73-\binom{7-t}3-\binom{s-1}3+\binom{s-1-t}3.
\]
For \(s=2,\dots,7\) the totals are \(50,60,65,65,59,49\), respectively. The lower bound follows directly by evaluating the formula. A single eight-facet contains at most 35 members of an intersecting four-family, since its four-faces pair off into complementary sets.

**Lemma 2.2 (pair completion).** For a supported pair \(P=\{x,y\}\), let \(\mathcal B\) be the members of \(\mathcal F\) avoiding \(P\). Keep all members that meet \(P\), and add all host four-faces through \(P\). The result is intersecting and noncentred provided \(\mathcal F\) has both an \(x\)-only and a \(y\)-only member with respect to \(P\). It is enough to add at least \(|\mathcal B|\) new members.

One explicit lower bound on the gain is the rank of the four-wedges of \(\mathcal B\) for generic columns in a six-dimensional space. To see this, the host pair tails through \(P\) span its entire second exterior power: a facet through \(P\) supplies six independent tail labels. The tails belonging to \(\mathcal F\) annihilate the omitted witness span under the perfect pairing of complementary exterior powers. At least its codimension many additional tails are required. Independence proved in any specialization persists generically because a nonzero minor is a polynomial. In particular ranks proved modulo a prime using integer columns certify at least the same ranks over the reals. The same argument works for complementary sizes two and three in dimension five.

**Lemma 2.3 (density and loss).** If the raw \(P\)-link has \(h\) pairs and the omitted witness span in Lemma 2.2 has rank \(b\), at least \(hb/15\) raw pairs are disjoint from some omitted witness. The raw pair count is either 15 (then the link is exactly one \(K_6\), and \(P\) lies in a unique eight-facet), or at least 20. The latter fact follows from the union of two six-cliques, or a single clique of size at least seven.

Here is the pair-level exterior sampling proof. For a hereditary host with minimum facet size at least \(m\), write \(L\) for its pair level, \(V\) for a generic \(m\)-dimensional column representation, and \(L_i=v_i\wedge V\). For any linear subspace \(W\subseteq\bigwedge^2 V\),
\[
  |\{e\in L:v_e\in W\}|/|L|\le\dim(W)/\binom m2.              \tag{1}
\]
Choose a uniform ordered edge. Its first label has distribution \(q_i=d_i/(2|L|)\le1/m\): every neighbor of \(i\) has at least \(m-2\) neighbors among the neighbors of \(i\), by extending the pair to a facet. Conditioned on \(i\), the second column is uniform on at least \(m-1\) neighbors, and at most \(\dim(W\cap L_i)\) can lie in the relevant proper quotient subspace. If that subspace is full the same probability bound \(\dim(W\cap L_i)/(m-1)\) is one. The vector \(q\) is a convex combination of uniform distributions on \(m\)-sets, since these are the vertices of the polytope \(\sum q_i=1,\ 0\le q_i\le1/m\). On an \(m\)-set, choose \(\dim W\) exterior-basis coordinates whose projection is injective on \(W\). The dimension of \(W\cap L_i\) is at most the number of chosen coordinates containing \(i\); their sum over those basis labels is \(2\dim W\). This proves (1), and its application with \(m=6\) to the annihilator of the witness span proves the gain. This is the pair-level version of [Peng–Wu’s exterior sampling inequality](https://github.com/zxcipo753/exterior-rank-hereditary-ekr-and-trees/blob/v1.0.0/manuscript/exterior_rank_hereditary_ekr_and_trees.tex).

**Lemma 2.4 (four-point core).** Suppose every member of \(\mathcal F\) meets a fixed four-set \(D\) at least twice, and every triple of \(D\) is supported. Opposite two-traces \(A,D\setminus A\) have cross-intersecting selected pair tails; their raw hereditary links, with the two unused core points deleted, have minimum facet size at least four. In dimension four their selected wedge spans annihilate one another. By (1), the sum of their two normalized selected densities is at most one. Choose the larger raw link in each pair of opposite traces. The three chosen pairs form a triangle or a star. Its majority or its \(K(x,D\setminus\{x\})\), respectively, retains every higher trace and contains all three chosen raw links. These candidates are noncentred by the supported pairs and triples of \(D\).

**Lemma 2.5 (a point with a short exterior witness list).** Let \(\mathcal B=\{B\in\mathcal F:x\notin B\}\) and let \(S\) be the support of the ambient link at \(x\). For \(Y\in\mathcal B\), the span of all host three-tail wedges meeting \(Y\), in dimension seven, is \(\sum_{y\in Y\cap S}v_y\wedge\bigwedge^2 V\), by taking a seven-face of the link at each such \(y\). Its annihilator is \(v_{Y\cap S}\wedge\bigwedge^{4-|Y\cap S|}V\). Thus the gain in the \(x\)-star when replacing \(\mathcal F\) by \(M(x,Y)\) is at least the witness span dimension minus the dimension of its intersection with this annihilator. In particular, independent witnesses and a wholly \(x\)-supported \(Y\) gain at least \(|\mathcal B|-1\) faces. This pays for every omitted witness except \(Y\), which remains. Noncentrality follows by the criterion for \(K\) above. Here “wholly \(x\)-supported” refers only to its individual points belonging to \(S\).

## 3. Competitors of covering number four

Appendix A proves the required comparison for \(\tau(\mathcal F)=4\). It uses the absolute bound \(|\mathcal F|\le64\) for intersecting four-graphs of cover number four and Zhang’s \(12n-61\) bound on an \(n\)-point ground with \(n>8\). In the latter application an ordinary maximal completion remains of cover number four and hence is not the exceptional family of cover number three. The proof selects a minimal family of occupied facets. Low overlaps lead to singleton or disjoint pair requirements inside each facet. The only high overlaps surviving Lemma 2.1 and the majority comparisons occur in clusters of eight-facets, with each cluster on at most ten labels. The final case is two eight-facets sharing seven points with a mixed exterior trace. The appendix resolves that case as well as the entire low-overlap case.

## 4. Competitors of covering number three

Define the supported triple basis
\[
\mathcal T=\{C\in\mathcal H^{(3)}:C\cap F\ne\varnothing\text{ for every }F\in\mathcal F\}.
\]
Every ambient extension of \(C\in\mathcal T\) to a four-face lies in \(\mathcal F\), by maximality. There are at least five such extensions from a containing facet. In particular, two members of \(\mathcal T\) cannot be disjoint: extend the first avoiding the second, using one of these extra points, to contradict transversality of the second. Thus a nonempty \(\mathcal T\) is intersecting and \(\tau(\mathcal T)\in\{1,2,3\}\). A three-transversal of \(\mathcal F\) always exists in this section; it need not be supported. These possibilities are exhaustive:

| Case | Appendix | Method |
| --- | --- | --- |
| \(\mathcal T=\varnothing\) | B.1 | Split along an unsupported three-cover. Pair completion or bounds on the six exact trace slices, followed by a facet-incidence comparison. |
| \(|\mathcal T|=1\) | B.2 | Retain the full triple star and compare against the three pair completions. Terminal bound uses a unique eight-facet. |
| \(|\mathcal T|\ge2,\ \tau(\mathcal T)=1\) | C | Factor a common point and use the covering number and degree of the resulting link graph. The low link-cover case is fully exhausted by paths, cycles and unions of two short paths. |
| \(\tau(\mathcal T)=2\) | D | Generate the ordinary intersecting bases from a marked two-cover, then use exact exterior ranks and finite trace certificates. Unbounded outer support is handled by independent-label peeling or a large-leaf argument. |
| \(\tau(\mathcal T)=3\) | E | Reduce to subfamilies of the eight ordinary maximal triple systems of cover number three, and verify an exact weighted local transfer. |

Appendix C can be read independently of the two finite basis classifications. Its center-link split uses a graph \(G=\{ab:xab\in\mathcal T\}\). Cover number one gives a pair common to all supported triples; cover number four and most cover-number-three cases use Lemma 2.5 or a direct pair completion. For the remaining maximum-degree-two graphs, cover number two yields precisely \(P_4,P_5,C_3,C_4,2P_3,K_2+P_3,2K_2\); the \(2K_2\) proof includes both distinct and coincident anchor facets. Any comparison produced in Appendices A–E is intersecting, noncentred, supported in \(\mathcal H^{(4)}\), two-covered, and at least as large as its comparator. This proves Theorem 1.

## 5. Reproducibility and references

The appendices give the detailed comparisons, not just an enumeration of sample hosts. The checks are finite because only core traces, or bounded-degree graphs with a small transversal, are enumerated. When independent witnesses are certified over \(\mathbb F_{65537}\), only a successful minor is used to prove the real lower bound. Cases of lower observed rank are retained in the residual branches. Weighted transfer inequalities are checked with integer or rational arithmetic. Appendix F provides the executable JavaScript snippets and verification commands. No randomized or floating-point optimization is an assumption of the theorem.

- Peter Borg, [*Non-trivial intersecting uniform sub-families of hereditary families*](https://www.um.edu.mt/library/oar/bitstream/123456789/49117/1/Non_trivial_intersecting_uniform_sub_families_of_hereditary_families.pdf#page=4), Discrete Mathematics 313 (2013), 1754–1761, Conjectures 2.2 and 2.4.
- [Frankl–Wang–Yang–Zhang, *The maximum size of intersecting k-graphs with covering number k*](https://arxiv.org/html/2610.37315v1), the recorded upper bound \(m(4)\le64\).
- Huajun Zhang, [*Large Maximal Intersecting Families with Covering Number at Least Three*](https://arxiv.org/html/2611.00149v1), Theorem 1.3.
- Long Lin, Peter Frankl and Hehui Wu, [*On the product of cross-intersecting families with maximal covering number*](https://arxiv.org/html/2606.01817v1), Theorems 1.7 and 1.8.
- Joanna Polcyn and Andrzej Ruciński, [*A hierarchy of maximal intersecting triple systems*](https://arxiv.org/html/1608.06114v1), Theorem 4.
- Vadim E. Levit and Eugen Mandrescu, [*A Set and Collection Lemma*](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v21i1p40/pdf), Lemmas 2 and 3; the application of Lemma 2 is Hajnal’s minimum-cover bound.
- Qian Peng and Peiwei Wu, [*Exterior rank, hereditary EKR, and trees*](https://zenodo.org/records/25021477), Theorem on exterior sampling and Corollary on two hereditary hosts. Lemma 2.3 includes the pair-level proof used here.