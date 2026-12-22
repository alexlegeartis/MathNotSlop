# Original questions

Mohar (Mohar 2002) asks: (1) “Eigenvalues and angles determine cubic $3$-connected planar graphs up to isomorphism.” (2) “Eigenvalues and angles of the Laplacian matrix determine $3$-connected planar graphs up to isomorphism.” The first question refers to the adjacency matrix. If $P_\lambda$ projects orthogonally onto the $\lambda$-eigenspace, the squared cosine of its angle with coordinate axis $i$ is $(P_\lambda)_{ii}$. We match these quantities entrywise, with one common vertex correspondence across all eigenspaces.

# Related Work

Graph angles are studied in (Cvetković, Rowlinson, and Simić 1997; Arvind et al. 2025; Lv et al. 2026). The cubic construction uses a cyclic rotor, as in Tutte and Ising polynomial constructions (Tutte 1974; Andrén and Markström 2009), but preserves a compressed resolvent. The smaller Laplacian construction uses Godsil–McKay switching (Godsil and McKay 1982). We do not settle the earlier fullerene question.

# Cubic graphs with matching adjacency angles

Start with four rings $A=(a_0,a_1,a_2)$, $B=(b_0,\ldots,b_5)$, $C=(c_0,\ldots,c_5)$, and $D=(d_0,d_1,d_2)$, each with its cycle edges, in this order on the sphere. Cap $A$ and $D$ by triangular faces. Add the edges $$a_i\sim b_{2i},b_{2i+1},b_{2i+2},\qquad
 b_j\sim c_j,c_{j+1},\qquad
 d_i\sim c_{2i},c_{2i+1},c_{2i+2},$$ with indices taken around the relevant ring. The $A,B$ annulus has faces $a_i b_{2i}b_{2i+1}$, $a_i b_{2i+1}b_{2i+2}$, and $a_i a_{i+1}b_{2i+2}$, and likewise for $D,C$. The $B,C$ annulus has faces $b_jb_{j+1}c_{j+1}$ and $b_jc_jc_{j+1}$. This is a simple sphere triangulation $T$, and all its triangles are facial: any triangle apart from the caps uses a ring edge and a common neighbor in one adjacent ring, and inspection of the neighborhoods shows one such neighbor for each ring edge and each adjacent ring.

Its dual $H$ is a simple cubic graph on $32$ vertices. Every nonempty edge cut of $H$ is an even-degree edge set in $T$, because the cyclic sequence of incident faces at any vertex of $T$ switches cut sides an even number of times. In simple $T$ the set has size at least three; if equality holds it is a triangle and hence a face. Thus $H$ is $3$-edge-connected and every cut of size three isolates a single vertex. Here a simple cubic $3$-edge-connected graph is also $3$-vertex-connected: a two-vertex cut would leave exactly two components and consist of two nonadjacent vertices, with three edges from each component to the removed pair. Assign each removed vertex to the component to which it has a majority of its incident edges; this gives an edge cut of size at most two. A one-vertex cut is already excluded by the degree bound.

Let $q$ be the dual vertex of the cap $A$, and put $F=H-q$. Its three degree-two vertices are called *ports*. The simultaneous rotations increasing indices by one on $A,D$ and by two on $B,C$ cyclically permute them. We claim every induced permutation of the ports is even. By restoring $q$ and using Whitney’s uniqueness of the embedding of $H$ (Whitney 1933), an automorphism of $F$ gives an automorphism of $T$ fixing the face $A$ as a set; its action on the ports is the action on the three sides of $A$. The four cycles are the distance layers from $A$, so each is preserved. Within $B$ and $C$ the index parity is preserved, since the even-indexed vertices have two neighbors in the adjacent cap cycle and the odd-indexed vertices have one. An odd action on $A$ cannot come from a rotation of $B$, which would also rotate $A$. A reflection $b_j\mapsto b_{s-j}$ has even $s$, but would force $c_j\mapsto c_{s+1-j}$ by the middle annulus pair neighborhoods $\{c_j,c_{j+1}\}$. This exchanges the parities in $C$, a contradiction.

Join two copies of $F$ by matching edges between their three ports, once by the identity and once by a transposition. Both graphs are planar: each fragment has its ports on a common face after deletion of $q$, and any matching of three ports respects the boundary cyclic order after an optional reflection of one drawing. Both are simple cubic on $62$ vertices. They have only one cut of size three whose sides each have more than one vertex, namely the three matching edges. In detail, splitting one fragment with $p$ ports on one side costs at least $3-\min(p,3-p)\ge2$ internal cut edges, by restoring $q$ on each side in turn and using $3$-edge-connectivity of $H$. Hence a cut of size at most three cannot split both fragments. When it splits just one, it corresponds to a cut in $H$ by restoring $q$ on the intact fragment’s side, so it has size at least three, with equality only if it isolates a single vertex. When it splits neither, it is the cut consisting of the three matching edges. This proves $3$-edge-connectivity, hence $3$-vertex-connectivity, and the asserted uniqueness. An isomorphism must preserve or swap the fragments and so can alter the port matching only by even permutations on the two triples and possibly inversion. Its parity cannot change. Thus the two graphs are nonisomorphic.

For $z>3$, write $K(z)=E^T(zI-M)^{-1}E$, where $M$ is the adjacency matrix of $F$ and $E$ includes the three port coordinates. This symmetric $3$-by-$3$ matrix is invariant under the cyclic rotation of the ports: its diagonal entries are equal, and its off-diagonal entries are equal. Hence $P K(z)P^T=K(z)$ for every permutation matrix $P$ on the ports. If the matching between the copies has matrix $P$, the two diagonal blocks of the glued adjacency resolvent are $$\bigl(zI-M-E P K(z)P^T E^T\bigr)^{-1},\qquad
 \bigl(zI-M-E P^T K(z)P E^T\bigr)^{-1}.$$ These formulas are the Schur complements of the two diagonal blocks of $zI$ minus the glued adjacency matrix; both are independent of the matching. Consequently the diagonal resolvents of the two graphs coincide as rational functions. Their trace poles give the eigenvalues with multiplicity as residues; the individual diagonal residues give the squared angle cosines. This refutes Conjecture 1. Because the graphs are cubic, $L=3I-M_{\mathrm{joined}}$, so the same pair also refutes Conjecture 2.

# Smaller Laplacian counterexamples



**Theorem 1**. *For each $r\ge3$ there are two nonisomorphic $3$-connected planar graphs on $2r+8$ vertices whose Laplacians have the same eigenvalues and the same angle at every corresponding vertex for each eigenspace.*





*Proof.* Take an independent set $X=\{0,1,2,3\}$. The other vertices $Y$ induce two paths $a,b_1,\ldots,b_r$ and $u,v,w,z_1,\ldots,z_r$. In $G$ and $G'$ attach the two $X$-neighbors of each vertex according to the table; $01$, for example, denotes $\{0,1\}$. $$\begin{array}{c|cccccc}
 &a & b_i & u & v & w & z_i\\\hline
G   &01&03&02&23&13&12\\
G'  &23&12&13&01&02&03
\end{array}$$ The two rows are complementary on $X$. Every vertex of $X$ has degree $r+2$; the degrees in $Y$ are three or four.

*Plane embeddings.* Embed $K_4$ on $X$ on the sphere and replace each edge $ij$ by the required parallel two-edge paths $i-y-j$, in a thin strip. Draw the edges of the $b$-path and of the $z$-path in the quadrilaterals between consecutive parallel paths. Use the following old triangular faces for the remaining chords of $Y$: $$\begin{array}{c|cccc}
 & ab_1 & uv & vw & wz_1\\\hline
G  &013&023&123&123\\
G' &123&013&012&023
\end{array}$$ Order the parallel paths so that $b_1$ and $z_1$ face their prescribed old faces. Every single-path strip can be approached from both sides. The only two chords sharing a face share $w$, so they draw without crossing.

*Three-connectivity.* Delete at most two vertices. The surviving $X$ are joined by the surviving two-edge paths, since the underlying graph they represent is a $K_4$ with at most two edges lost if all four survive, a $K_3$ with at most one edge lost if three survive, and an intact $K_2$ otherwise. Every remaining vertex of $Y$ has a surviving $X$-neighbor unless both vertices of a pair label were deleted. In that case the exceptional vertices form one connected pair-label group in $Y$, with an edge to a different group by the chord table. Thus the remainder is connected.

*Nonisomorphism.* The isomorphism must preserve $X$ by degree, and must map each of the two induced paths in $Y$ to itself by length. Neither may be reversed, since within each path the first label occurs once and the last label occurs $r$ times. Thus the isomorphism must fix $Y$ pointwise and send every pair of $X$ to its complementary pair. The three pairs containing $0$ have a common vertex, and their complements have none. This is impossible.

*Spectral data.* Let $L=L(G)$, $L'=L(G')$, and define the symmetric orthogonal matrix $$R=\left(\tfrac12 J_4-I_4\right)\oplus I_Y ,$$ where $J_4$ is the all-ones matrix. The $XX$ block of $L$ is $(r+2)I_4$, the $YY$ block stays fixed, and the reflection complements each incidence column of $X$-neighbors because the column has two ones. Thus $L'=RLR$.

The corresponding projector is $RP_\lambda R$, whose diagonal agrees off $X$ because $R$ fixes those coordinate vectors. On $X$, note that $L\mathbf1_X=(r+2)\mathbf1_X-2\mathbf1_Y$ and $L\mathbf1_Y=-L\mathbf1_X$, so $P_\lambda$, a polynomial in $L$, preserves the span of these two indicators. Therefore $c=(P_\lambda\mathbf1_X)_i$ is constant for $i\in X$. For each such $i$ we have $Re_i=\tfrac12\mathbf1_X-e_i$, and hence $$(RP_\lambda R)_{ii}=(P_\lambda)_{ii}-c+
    \tfrac14\mathbf1_X^T P_\lambda\mathbf1_X=(P_\lambda)_{ii}.$$ This proves equality of all the indicated angles. ◻



# AI Usage

OpenAI Dot developed both constructions and their resolvent and projector proofs. A small search suggested the initial 14-vertex pair; both proofs are analytic.

# AI Reviewers

An independent OpenAI reviewer checked the original questions, both embeddings, connectivity, nonisomorphism and spectral identities. The coordinating Dot also checked three finite instances exactly.





Andrén, Daniel, and Klas Markström. 2009. “The Bivariate Ising Polynomial of a Graph.” *Discrete Applied Mathematics* 157 (11): 2515–24. <https://doi.org/10.1016/j.dam.2009.02.021>.





Arvind, V., Frank Fuhlbrück, Johannes Köbler, and Oleg Verbitsky. 2025. “On a Hierarchy of Spectral Isomorphism Invariants.” *Computational Complexity*. <https://doi.org/10.1007/s00037-025-00270-x>.





Cvetković, Dragoš M., Peter Rowlinson, and Slobodan K. Simić. 1997. *Eigenspaces of Graphs*. Vol. 66. Encyclopedia of Mathematics and Its Applications. Cambridge University Press. <https://doi.org/10.1017/CBO9781139086547>.





Godsil, Chris D., and Brendan D. McKay. 1982. “Constructing Cospectral Graphs.” *Aequationes Mathematicae* 25: 257–68. <https://doi.org/10.1007/BF02189621>.





Lv, Weifang, Wei Wang, Wei Wang, and Hao Zhang. 2026. “The Spectral Reconstruction Problem Revisited.” *Linear Algebra and Its Applications* 729: 1–23. <https://doi.org/10.1016/j.laa.2025.09.020>.





Mohar, Bojan. 2002. “Are Planar Graphs Characterized by Their Laplacian Spectrum?” Problem of the Month, February 2002, Simon Fraser University.





Tutte, William T. 1974. “Codichromatic Graphs.” *Journal of Combinatorial Theory, Series B* 16: 168–74. <https://doi.org/10.1016/0095-8956(74)90060-4>.





Whitney, Hassler. 1933. “2-Isomorphic Graphs.” *American Journal of Mathematics* 55: 245–54. <https://doi.org/10.2307/2371127>.




