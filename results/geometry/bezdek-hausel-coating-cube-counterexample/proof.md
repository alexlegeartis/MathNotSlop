# Coating a cube by fewer cubes (Bezdek–Hausel, 1994)

Károly Bezdek, Tamás Hausel, "Coating by Cubes", Beiträge zur Algebra und Geometrie / Contributions to Algebra and Geometry 35 (1994), no. 1, 119–123. Received 14 Oct 1993, published 1994. Direct original PDF https://emis.de/ft/11421 ; p. 120/PDF page 2 https://emis.de/ft/11421#page=2 . Visual screenshot verified on Dec 26, 2026.

Problem 2 (p.120): “Prove or disprove that the minimum number of \(d\)-cubes that can coat a \(d\)-cube in \(E^d\) is \(2^{d-1}+2\), where \(d\ge 2\).”

Source p119 definition: convex \(d\)-polytopes \(P_0,P_1,\ldots,P_N\) have pairwise disjoint interiors, and coating means \(P_0\subset \operatorname{int}(\bigcup_{i=0}^N P_i)\). Thus \(P_0\) is an entire closed cube, all coating members lie externally (interiors do not overlap), and the union including \(P_0\) contains an open neighborhood of \(P_0\). No equality of edge lengths, and ordinary cubes, not restricted to translations (the two preceding theorem/corollary conditions impose specific edge-length hypotheses explicitly). Our witnesses all happen to be axis-parallel.


## Theorem (counterexample for every dimension at least five)

Write \(C_m=[0,1]^m\) and \(c_d\) for the minimum number of cubes coating \(C_d\) in the source sense. Then for any \(1\le k<d\),
\[
c_d\le 2^k+2^{d-k+1}-2.
\]
In particular, choosing \(k=\lfloor(d+1)/2\rfloor\) gives \(c_d<2^{d-1}+2\) for all \(d\ge5\); in dimension 5, fourteen cubes suffice, not eighteen. This also improves the proposed exponential growth to \(O(2^{d/2})\) as an upper bound only.

### Proof of general bound

Let \(\ell=d-k\). The source's Theorem (1), printed p119, constructs a coating of \(C_k\) by exactly \(2^k\) axis-parallel cubes \(Q_i\) all of any prescribed common side length \(L>1\) (scale the theorem from a smaller central cube of length \(\lambda=1/L\) and unit coating cubes). Theorem (2) with central edge length 1 constructs a coating of \(C_\ell\) by \(2^{\ell+1}-2\) axis-parallel unit cubes \(R_j\). Both coatings have pairwise disjoint interiors including their respective central cube. We use these earlier results as the two input constructions, not as new claims.

Let \(J=[(1-L)/2,(1+L)/2]^\ell\), an \(\ell\)-cube of side length \(L\) strictly containing \(C_\ell\) in its interior. In \(\mathbb R^d=\mathbb R^k\times\mathbb R^\ell\), take the two families
\[
 A_i=Q_i\times J,\qquad B_j=C_k\times R_j.
\]
Each \(A_i\) is an axis-parallel \(d\)-cube of length \(L\) and each \(B_j\) is an axis-parallel \(d\)-cube of length 1. Interiors of distinct \(A_i\)'s are disjoint by their first factors; interiors of distinct \(B_j\)'s by their second factors. Every \(A_i\) is interior-disjoint from every \(B_j\) and the central cube because \(\operatorname{int}Q_i\cap\operatorname{int}C_k=\varnothing\); each \(B_j\) is interior-disjoint from the central cube by the corresponding condition on \(R_j,C_\ell\).

Compactness of the central cubes in their open coating neighborhoods yields some \(\epsilon>0\) such that
\([-\epsilon,1+\epsilon]^k\subset C_k\cup\bigcup_iQ_i\) and \([-\epsilon,1+\epsilon]^\ell\subset C_\ell\cup\bigcup_jR_j\), and also \([-\epsilon,1+\epsilon]^\ell\subset J\) after decreasing \(\epsilon\). For any point in \([-\epsilon,1+\epsilon]^d\), either its first factor belongs to some \(Q_i\) (then it lies in \(A_i\)), or belongs to \(C_k\) and its second factor lies in \(C_\ell\) or an \(R_j\) (then it lies in the central cube or a \(B_j\)). Thus their union contains the entire product neighborhood, including around the ridges and vertices of \(C_d\). The strict estimate follows since \(k\ge3,\ell\ge2\) for \(d\ge5\), so \(2^k\le2^{d-2}\) and \(2^{\ell+1}\le2^{d-2}\). In d=5 the count is \(8+8-2=14<18\). QED.

## Completely explicit independent 5D witness

This table gives a direct geometric verification in the first refuted dimension. Put \(C_5=C_3\times C_2\). For each pair \((v,s)\) in the table, take the three-dimensional orthant with vertex \(v\in\{0,1\}^3\) and direction sign \(s\in\{+,-\}^3\). Truncate each coordinate ray at length 2 from \(v\) to obtain the side-2 cube \(Q\); use \(Q\times[-1/2,3/2]^2\) for the first eight coating cubes. All such products have side length 2.

| Anchor \(v\) | signs \(s\) | covered open ternary cell count |
|---|---|---:|
| (0,1,0) | +++ | 4 |
| (0,1,1) | +-+ | 4 |
| (1,1,1) | +-- | 4 |
| (1,0,1) | --- | 4 |
| (1,0,0) | -+- | 4 |
| (1,1,0) | ++- | 1 |
| (0,0,0) | -++ | 4 |
| (0,0,1) | --+ | 1 |

A ternary cell is the product of three intervals \(I_0=(-\infty,0), I_1=(0,1), I_2=(1,\infty)\). With anchor bit \(v_i\), the sign \(+\) covers digit \(r_i\ge v_i+1\), sign \(-\) covers digit \(r_i\le v_i\). The cell sets of the eight rows are respectively \( \{1,2\}\times\{2\}\times\{1,2\}\), \(\{1,2\}\times\{0,1\}\times\{2\}\), \(\{2\}\times\{0,1\}\times\{0,1\}\), \(\{0,1\}\times\{0\}\times\{0,1\}\), \(\{0,1\}\times\{1,2\}\times\{0\}\), \(\{2\}\times\{2\}\times\{0\}\), \(\{0\}\times\{1,2\}\times\{1,2\}\), and \(\{0\}\times\{0\}\times\{2\}\). These are pairwise disjoint, do not contain \((1,1,1)\), and their cardinalities sum to 26. (The table was generated via an exact finite cover of the 26 cells.) Consequently their closed orthants together with \(C_3\) cover all of \(\mathbb R^3\), and interiors of these nine sets are pairwise disjoint. Since every coordinate of any point of \([-1/2,3/2]^3\) differs from its orthant anchor by at most \(3/2\), truncating at length 2 still covers this box together with \(C_3\).

For the remaining six unit squares \(R_j\) in the second block, take
\[
 \begin{array}{lll}
[-1/2,1/2]\times[-1,0],&
[1/2,3/2]\times[-1,0],&
[-1/2,1/2]\times[1,2],\\
[1/2,3/2]\times[1,2],&
[-1,0]\times[0,1],&
[1,2]\times[0,1].
\end{array}
\]
Their interiors, and that of \(C_2\), are disjoint; their union with \(C_2\) includes \([-1/2,3/2]^2\), by the three horizontal bands \(y\le0,0\le y\le1,y\ge1\). Take the six \(C_3\times R_j\) unit five-dimensional cubes. First and second families cannot overlap interiors by their first factors. Together with \(C_5\), the total fourteen coating cubes cover \([-1/2,3/2]^5\) by the same product argument, certifying every face, edge and corner without any limiting or approximate argument.


**AI Usage:** OpenAI Dot located the source, derived the product construction and orthant certificate, and checked priority. The proof is direct.

**AI Reviewers:** A separate root OpenAI Dot review checked the original formulation, proof and explicit certificate. No Lean formalization is claimed.

