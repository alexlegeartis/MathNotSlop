# A linear-gap refutation of the multicyclic graph-energy conjecture (2012)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 27 December 2026; revised 31 December 2026.

## Abstract

We disprove the proposed balanced two-hub maximizer of adjacency energy among connected multicyclic graphs in Aouchiche, Caporossi and Hansen (2012). For every $r\ge256$ and $n\ge6r+4$, a chain of $r$ six-cycles joined to a path has strictly greater energy. A trace estimate bounds the cost of the concentrated bridge stars by order $\sqrt r$, while an explicit orthogonal rotation yields a gain linear in $r$ from pairing cycle blocks.

For a finite simple connected graph $G$ on $n$ vertices with $n-1+r$ edges, call $r$ its cyclomatic number. Its adjacency energy is $E(G)=\sum_i|\lambda_i(A_G)|$, where $A_G$ is its adjacency matrix. In a study of maximum energy, Aouchiche, Caporossi and Hansen posed the following question.

> For connected graphs of cyclomatic number $r$ on $n\ge6r+4$ vertices, is energy maximized uniquely by attaching $\lceil r/2\rceil$ and $\lfloor r/2\rfloor$ copies of a six-cycle by single edges to the two endpoints of a path on $n-6r$ vertices?
>
> [Aouchiche–Caporossi–Hansen (2012), Conjecture 5.13, p. 196](https://doi.org/10.1007/s13675-012-0001-9) (paraphrased; journal volume 2013).

We denote the conjectured graph by $F_{r,n}$ and put $\ell=n-6r$, $p=\lceil r/2\rceil$, $q=\lfloor r/2\rfloor$. The strict energy increase upon joining components by a bridge was already known (Day–So; Li–Shi–Gutman). Here we quantify a fixed gain when two six-cycles are joined and compare that gain over many pairs with the energy of the two bridge stars.

**Theorem.** For every integer $r\ge256$ and $n\ge6r+4$, there is a connected bipartite cactus $G_{r,n}$ on $n$ vertices, of maximum degree three, with exactly $r$ cycles, such that

$$E(G_{r,n})-E(F_{r,n})\ge2\lfloor r/2\rfloor\gamma-2(\sqrt p+\sqrt q)>0,\qquad\gamma=\frac{\sqrt{73}-8}{3}.$$

In particular $r=256$, $n=1540$ yields a counterexample to Conjecture 5.13.

*Proof.* For a real symmetric matrix $A$, write $\mathcal E(A)=\sum_i|\lambda_i(A)|$. We will use the orthogonal trace characterization

$$\mathcal E(A)=\max_{O\text{ orthogonal}}\operatorname{tr}(O^T A).\tag{1}$$

Indeed, diagonalize $A$ orthogonally. Each diagonal entry of an orthogonal test matrix in that eigenbasis has absolute value at most one, giving the upper bound; taking the diagonal of signs of the eigenvalues (choosing sign $+1$ at zero) attains it. In particular $\mathcal E$ obeys the triangle inequality. If a matrix is partitioned into diagonal blocks, its energy is at least the sum of their energies: use a block-diagonal orthogonal test attaining the energy of each block in (1). Equality holds for block-diagonal matrices themselves by spectral decomposition. These observations are familiar trace-norm inequalities; see also Day and So (2007) and Li, Shi and Gutman (2012).

### The two hub stars

The disjoint base of $F_{r,n}$ consists of $r$ copies of $C_6$ and a path $P_\ell$. Their total energy is $8r+E(P_\ell)$, as $E(C_6)=8$ (also computed below). The added edges form two disjoint stars with $p$ and $q$ leaves respectively, and isolated vertices. A star with $s>0$ leaves has nonzero eigenvalues $\sqrt s,-\sqrt s$: its adjacency acts on the plane spanned by the center vector and the normalized sum of the leaf vectors by exchanging them with multiplier $\sqrt s$, and vanishes on the orthogonal complement. Thus its energy is $2\sqrt s$, also valid for $s=0$. Since $\ell\ge4$, the hub centers are distinct. By the triangle inequality,

$$E(F_{r,n})\le8r+E(P_\ell)+2\sqrt p+2\sqrt q.\tag{2}$$

This upper bound is sublinear in the number of added bridges beyond the fixed base energy.

### The gain from one paired bridge

Label the two parts of a six-cycle by $L_0,L_1,L_2$ and $R_0,R_1,R_2$, with edges $L_iR_i,L_iR_{i+1\bmod3}$. Its off-diagonal adjacency block is $B=I+P$, where $P$ is a three-cycle permutation matrix. Let $J$ be the all-ones $3\times3$ matrix. Then $B^TB=I+J$, its positive square root is $S=I+J/3$, and $U=B-J/3$ is orthogonal, with

$$B=US,\qquad U^T\boldsymbol{1}=\boldsymbol{1},\qquad\operatorname{tr}S=4.$$

Indeed $J^2=3J$ and $BJ=B^TJ=2J$ give these identities by multiplication. The symmetric adjacency $\begin{pmatrix}0&B\\ B^T&0\end{pmatrix}$ squares to the block matrix with diagonal blocks $BB^T$ and $B^TB$. Both have positive square roots of trace four (they are $USU^T$ and $S$), so the trace of the positive square root of the squared adjacency is eight, which by the spectral theorem is its energy.

Join two such cycles by an edge from the first $L_0$ to the second $R_0$. With all left vertices followed by all right vertices, the off-diagonal block of the joined adjacency is

$$M=\begin{pmatrix}B&e_0e_0^T\\ 0&B\end{pmatrix}.$$

Let $Q=\operatorname{diag}(U,U)$. Then

$$A_0=Q^TM=\begin{pmatrix}S&(U^Te_0)e_0^T\\0&S\end{pmatrix}.$$

Write $x=(U^Te_0,0)$ and $y=(0,e_0)$ as vectors in the two disjoint blocks of $\mathbb R^6$. They are orthonormal, their nonzero blocks each have coordinate sum one, and hence

$$x^TA_0x=y^TA_0y=4/3,\quad x^TA_0y=1,\quad y^TA_0x=0,\qquad\operatorname{tr}A_0=8.$$

For $c^2+s^2=1$ let $R$ be the rotation with $Rx=cx-sy$, $Ry=sx+cy$ and identity on the orthogonal complement. Its trace pairing is

$$\operatorname{tr}(R^T A_0)=8+(c-1)(x^TA_0x+y^TA_0y)+s(x^TA_0y-y^TA_0x)=\frac{16}{3}+\frac83c+s.$$

Choose $c=8/\sqrt{73}$ and $s=3/\sqrt{73}$, so this trace equals $8+\gamma$. The orthogonal matrix

$$O=\begin{pmatrix}0&QR\\(QR)^T&0\end{pmatrix}$$

is a valid test for the full symmetric adjacency of the joined cycles. Its trace pairing with that adjacency is $2\operatorname{tr}(R^T Q^TM)$. By (1), the joined pair therefore has energy at least $16+2\gamma$. The explicit rotation gives a quantitative gain, rather than only strict increase under bridge addition.

### A chain and the strict gap

Take the disjoint path on $\ell$ vertices and $r$ labelled copies of the six-cycle above. Join the last path endpoint to $R_0$ of the first cycle, and $L_0$ of each cycle to $R_0$ of the next cycle. Denote the resulting graph by $G_{r,n}$. All cycles have the same left/right convention and the path can be colored so that its last endpoint is left, hence the graph is bipartite. The incoming and outgoing vertices of every intermediate cycle are distinct, giving maximum degree exactly three. Every joining edge is the only edge across its corresponding cut of the ordered blocks, hence is a bridge. It follows that every simple cycle is contained in an original six-cycle block. The graph is therefore a cactus with exactly $r$ cycles having pairwise disjoint vertex sets. It is connected, with

$$|V(G_{r,n})|=\ell+6r=n,\qquad |E(G_{r,n})|=(\ell-1)+6r+r=n-1+r.$$

The graph has precisely the order and cyclomatic number required by the conjecture. Partition its vertices into consecutive pairs of cycles, the final singleton cycle if $r$ is odd, and the path. Each paired diagonal block has energy at least $16+2\gamma$ by the construction above. All inter-block edges contribute zero to a block-diagonal trace test attaining each block's energy, so (1) gives

$$E(G_{r,n})\ge8r+E(P_\ell)+2\lfloor r/2\rfloor\gamma.\tag{3}$$

Subtract (2). For the strict sign, $\sqrt{73}>427/50$ (square both sides), and consequently $\gamma>9/50$. Moreover for $r\ge256$,

$$\frac{9(r-1)}{50\sqrt r}\ge\frac{2295}{800}>2\sqrt2.$$

The first inequality uses the monotonicity of $\sqrt r-1/\sqrt r$, and the second follows by squaring. Thus

$$2\lfloor r/2\rfloor\gamma>\frac9{50}(r-1)>2\sqrt{2r}\ge2(\sqrt p+\sqrt q),$$

where the last inequality is Cauchy–Schwarz and $p+q=r$. This proves the claimed strict gap. In particular the energy difference is at least $\gamma r-\gamma-2\sqrt{2r}$, uniformly in $n$; it grows at least linearly up to the displayed square-root correction. Taking $r=256$ and $\ell=4$ gives $n=1540$. □

## Related work and scope

The general edge-cut energy inequality and strict bridge case were established by Day and So (2008); see also Li, Shi and Gutman (Theorem 4.20 and Corollary 4.6). In particular positivity of the gain from joining two six-cycles is known; together with the chain-versus-hubs comparison this would yield a qualitative sufficiently-large-$r$ refutation. The explicit test above yields the stated linear lower bound and concrete threshold $r\ge256$. Li et al. (2014, Theorem 2.5) and Li, Mao and Wei (2015, Theorem 1.3) studied the separate tricyclic conjecture in bipartite classes with three vertex-disjoint cycles, successively reducing exceptional families. Our result does not determine the true extremum and does not settle the separate fixed three- and four-cycle conjectures.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/e5935096e3cb70e404e8f0455105afaa070efe1f/results/combinatorics-and-graph-theory/aouchiche-caporossi-hansen-multicyclic-energy/lean) models the construction using finite simple graphs and their real symmetric adjacency matrices, with energy defined as the sum of absolute eigenvalues. The checked proof uses the orthogonal trace characterization (1), actual block additivity and pinching, explicit six-cycle polar identities, a symbolic orthogonal rotation, and exact star energies. Connectivity, all undirected edge counts, bipartiteness, the degree bound and its attainment, the geometric simple-cycle count and disjoint cycle supports, and the strict inequality for all $r\ge256$ and $n\ge6r+4$ are checked. All thirteen exact modules were independently replayed using Lean 4.33.1 and Mathlib; only standard Lean axioms are used, with no external theorem hypotheses (grade A).

## AI Usage

OpenAI Dot developed the hub bound, explicit two-cycle rotation and chain construction. This revision follows the checked symmetric trace-test proof, and makes the precise attachment labels and graph counts explicit.

## AI Reviewers

Separate OpenAI Dot researchers checked the original question, mathematical proof and scope. An independent reviewer replayed all thirteen exact Lean modules.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/combinatorics-and-graph-theory/aouchiche-caporossi-hansen-multicyclic-energy/note.pdf) used a bipartite singular-value bound and described pinching by averaging sign conjugates. This revision follows the formally checked symmetric trace argument, states the chain labels and uniform lower bound explicitly, credits related results and records the independent replay. The conclusions are unchanged.

## References

- M. Aouchiche, G. Caporossi, P. Hansen. Open problems on graph eigenvalues studied with AutoGraphiX. *EURO J. Comput. Optim.* 1, 181–199 (2013). [DOI](https://doi.org/10.1007/s13675-012-0001-9).
- J. Day, W. So. Singular value inequality and graph energy change. *Electronic J. Linear Algebra* 16, 291–299 (2007). [DOI](https://doi.org/10.13001/1081-3810.1202).
- J. Day, W. So. Graph energy change due to edge deletion. *Linear Algebra Appl.* 428(8–9), 2070–2078 (2008). [DOI](https://doi.org/10.1016/j.laa.2007.11.009).
- X. Li, Y. Shi, I. Gutman. *Graph Energy*. Springer (2012). [DOI](https://doi.org/10.1007/978-1-4614-4220-2).
- X. Li, Y. Shi, M. Wei, J. Li. On a conjecture about tricyclic graphs with maximal energy. *MATCH* 72(1), 183–214 (2014). [arXiv:1312.0204v2](https://arxiv.org/abs/1312.0204v2).
- X. Li, Y. Mao, M. Wei. More on a conjecture about tricyclic graphs with maximal energy. *MATCH* 73(1), 11–26 (2015). [Article](https://match.pmf.kg.ac.rs/electronic_versions/Match73/n1/match73n1_11-26.pdf).
