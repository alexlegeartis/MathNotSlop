# First Countability in the Hyperspace of Convergent Sequences (2018)

## Question and theorem

Let \(X\) be Hausdorff and \(\mathcal S_c(X)\) be the Vietoris hyperspace of nontrivial convergent sequences, viewed as infinite sets including their limits. Camargo, Maya and Pellicer-Covarrubias ask in [Question 3.11, p. 18 (2018)](https://arxiv.org/pdf/1802.00725v1#page=18), repeated as [Question 4.11, p. 203 (2020)](https://ri.uaemex.mx/bitstream/handle/20.500.11799/109704/2020%20CM%20183-212.pdf?isAllowed=y&sequence=1#page=21), whether first countability can be removed from either of their equivalences: local path connectedness of \(X\) versus that of \(\mathcal S_c(X)\), and joint path connectedness/local path connectedness of \(X\) versus both of the hyperspace.

**Theorem.** There is a Hausdorff, path-connected, locally path-connected space \(X\), without isolated points, for which \(\mathcal S_c(X)\) is nonempty but neither path connected nor locally path connected.

> Can the assumption on first countability be removed in Corollary 3.9 or Corollary 3.10?
>
> [Original arXiv v1, Question 3.11, p. 18](https://arxiv.org/pdf/1802.00725v1#page=18)

## Construction

As a set take points \(p,x_n\), \(n\ge1\), and \((n,m,t)\) for \(n,m\ge1\) and \(0<t<1\), all distinct. For each \(n,m\) map \([0,1]\) injectively to \(X\) by sending \(0\) to \(p\), \(1\) to \(x_n\), and \(t\in(0,1)\) to \((n,m,t)\). Write this map \(e_{nm}\) and its image \(E_{nm}\). Declare \(U\subset X\) open if

1. \(e_{nm}^{-1}(U)\) is relatively open for every \(n,m\).
2. If \(p\in U\), some \(N\) has the property that for every \(n\ge N\), all but finitely many \(m\) satisfy \(E_{nm}\subset U\). The exceptions may depend on \(n\).

These conditions define a topology (for finite intersections containing \(p\), take the maximum threshold and the union of the finite exceptions). The edge maps are continuous. Interior-edge intervals are open; for \(0<a<1\), the sets
\[
T_n(a)=\{x_n\}\cup\{(n,m,t):t>a\},\qquad
X\setminus(\{x_n\}\cup\{(n,m,t):t\ge a\})
\]
are disjoint and open, and the second contains \(p\). These sets separate distinct vertices and separate \(p\) from a point on any fixed group; sufficiently high terminal thresholds and interior intervals separate a terminal vertex from an interior point. Two interior points are separated by their edge intervals. Thus \(X\) is Hausdorff; each edge is an embedded arc by compactness. Every point joins \(p\) along an edge, so \(X\) is path connected and has no isolated points.

For local path connectedness, use interior intervals; at \(x_n\), take terminal intervals on each of its edges inside a given neighborhood avoiding \(p\). At \(p\), let \(U\) have threshold \(N\). For \(n<N\), take initial intervals on all edges within \(U\), excluding the terminal vertices. For \(n\ge N\), include all whole edges contained in \(U\), and on each remaining edge choose disjoint initial and terminal intervals inside \(U\). Both endpoints of the latter edges are in \(U\) because at least one full edge in the group is in \(U\). The union is open, contained in \(U\), and path connected: each initial interval joins \(p\) and each terminal interval joins its \(x_n\), connected to \(p\) by an included full edge. This gives an open path-connected neighborhood base.

Condition 2 gives \(x_n\to p\); put \(S=\{p\}\cup\{x_n:n\ge1\}\in\mathcal S_c(X)\). If \(U_i\) is any sequence of open neighborhoods of \(p\), choose distinct groups \(n_i\) above their thresholds and an included whole edge in each. Removing the chosen midpoints gives an open neighborhood of \(p\) containing none of the \(U_i\) in its entirety. Thus \(p\) is not first countable.

## Compact-set obstruction

For compact \(K\subset X\), let
\[
J(K)=\{n:(n,m,1/2)\in K\text{ for some }m\}.
\]
It is finite: otherwise choose one midpoint per such group. The chosen set is closed since its complement meets both defining open conditions and omits at most one edge per group; it is discrete by interior intervals. This is impossible for an infinite closed discrete subspace of compact \(K\).

Define \(U_n=T_n(1/2)\) and \(V_n=X\setminus(\{x_n\}\cup\{(n,m,t):t\ge1/2\})\). These are disjoint open sets; if \(n\notin J(K)\), their union contains \(K\).

For a continuous path \(\gamma:[0,1]\to\mathcal S_c(X)\), the union \(K=\bigcup_s\gamma(s)\) is compact: an open cover of \(K\) has a finite subfamily covering each compact \(\gamma(s)\); the upper Vietoris condition for their union holds on a neighborhood of \(s\); finitely many such parameter neighborhoods suffice. For every \(n\notin J(K)\), meeting \(U_n\) is an open condition along the path and its complement, being contained in \(V_n\), is also open. Thus the indicator is constant along the path.

If \(\gamma(0)=S\), then \(\gamma(1)\) meets \(U_n\) for all but finitely many \(n\). In particular there is no path from \(S\) to any convergent sequence supported in finitely many edge groups. Such sequences exist on \(E_{11}\), so \(\mathcal S_c(X)\) is not path connected.

## Local obstruction

For a basic Vietoris neighborhood \(\langle O_1,\ldots,O_k\rangle\) of \(S\), choose \(s_i\in S\cap O_i\) for every \(i\), and \(j\) with \(p\in O_j\). Take infinitely many distinct points on \(E_{11}\cap O_j\) tending to \(p\), adjoin \(p\) and the finitely many \(s_i\), and call the result \(T\). Then \(T\) is in this neighborhood in \(\mathcal S_c(X)\), but supported in finitely many groups and hence outside the global path component of \(S\). No neighborhood of \(S\), open or not, is path connected. Both original alternatives are refuted.

## Related Work

[García-Ferreira and Ortiz-Castillo (2015)](https://doi.org/10.1016/j.topol.2015.05.022) showed that path connectedness of the Warsaw circle does not imply path connectedness of its sequence hyperspace; that space is not locally path connected. [López-Ortega and Pellicer-Covarrubias (2018), Theorem 3.8](https://www.jstage.jst.go.jp/article/qagt/36/1/36_49/_pdf/-char/en#page=6) assumes first countability. The reverse implications are already in the original article. [Illanes (2020)](https://doi.org/10.1016/j.topol.2020.107167) gives path connectedness under contractibility, a different hypothesis. [Pellicer Covarrubias (2024), Corollaries 6.12–6.13](https://repositorio.buap.mx/rdgp/public/inf_public/2024/3/Topologia_y_sus_aplicaciones_10_con_portada.pdf#page=107) still states both equivalences with first countability. No claim is made for compact or contractible \(X\).

## AI Usage and Reviewers

OpenAI Dot developed the construction, proof and source checks, and assisted in preparing this note. A separate OpenAI Dot researcher independently checked the proof, historical statements and scoped priority. No formal verification or absolute firstness is asserted.
