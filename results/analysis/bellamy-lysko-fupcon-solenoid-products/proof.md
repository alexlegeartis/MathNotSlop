# Connected neighborhoods of full-projection continua in products of solenoids (2014)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 777

Alexey Kravatskiy · Research led by OpenAI Dot

First published 23 December 2026; revised 31 December 2026.

## Question and theorem

A product $X=\prod_{i\in I}X_i$ has the *fupcon property* if every nonempty compact connected $M\subset X$ that projects onto each factor is contained in a connected open subset $V$ of every open neighborhood $O\supset M$. Bellamy and Łysko, [Section 6, Question (4), p. 230 (2014)](https://topology.nipissingu.ca/tp/reprints/v44/tp44020.pdf#page=9), ask whether this property holds for the product of two nonhomeomorphic solenoid groups (paraphrased). Illanes repeats this question in [2017, p. 507, item G](https://doi.org/10.1016/j.topol.2017.08.029). Boroński, Illanes and Márquez prove the positive stationary pairwise coprime case in [their 2020 paper](https://doi.org/10.4064/fm678-3-2019), [arXiv:1812.02480v1, p. 3](https://arxiv.org/pdf/1812.02480v1#page=3). Prajs's [2008 paper, Corollaries 4.2 and 4.7](https://topology.nipissingu.ca/tp/reprints/v32/tp32027.pdf#page=11) implies the negative pair criterion via semi-indecomposability, as explained below. The positive classification for nonstationary presentations uses eventual stabilization of winding residues.

Write $\mathbb T=\mathbb R/\mathbb Z$ additively. A denominator sequence $D=(d_n)_{n\ge0}$ has $d_0=1$, positive integers $d_n\mid d_{n+1}$, and is unbounded. Its solenoid is

$$S(D)=\{x\in\mathbb T^{\mathbb N}:x_k=(d_n/d_k)x_n\ (k\le n)\}.$$

We use $\pi_n$ for stage projection, including the simultaneous projection for products. In a prime presentation $d_n=\prod_{k<n}p_k$. Signed bonding degrees can be made positive by multiplying successive coordinates by the accumulated signs. Factoring each positive degree into primes inserts intermediate coordinates, determined uniquely by the later original coordinate; this gives continuous inverse maps. Repeated denominators can likewise be removed.

**Theorem.** For arbitrary index set $I$ and denominator sequences $D_i=(d_{i,n})_{n\ge0}$, the product $X=\prod_{i\in I}S(D_i)$ has the fupcon property if and only if $\gcd(d_{i,n},d_{j,n})$ is bounded as $n$ varies for every distinct pair $i,j$. Equivalently, the prime presentations of each pair have disjoint supports after deleting finite prefixes. In the stationary case $d_{i,n}=b_i^n$, $b_i\ge2$, this means exactly pairwise coprimality of the integers $b_i$. In particular the nonhomeomorphic $6$-adic and $2$-adic solenoids give a negative answer to Bellamy and Łysko's question.

## Proof

*The local obstruction.* The real flow $s_D:\mathbb R\to S(D)$ has coordinates $(s_D(t))_n=t/d_n\pmod1$. It is a continuous homomorphism, injective since $d_n$ is unbounded, and dense since every basic neighborhood contains a sufficiently late stage fiber through its center and the flow is onto at every stage. The closed subgroup $S(D)$ of the compact product is compact and, as the closure of the flow, connected. The kernel of each $\pi_N$ is totally disconnected: its stage $n\ge N$ coordinate lies in a finite torsion subgroup, so any connected subset is constant at every coordinate.

Let $J=\mathbb T\setminus\{-1/2\pmod1\}$ with continuous real representatives $u:J\to(-1/2,1/2)$ and $O_D=\pi_0^{-1}(J)$. On a connected subset $C\subset O_D$ the continuous map

$$x\mapsto x-s_D(u(\pi_0x))$$

lies in the totally disconnected kernel of $\pi_0$, hence is constant. But if $C$ were nonempty and open, for $x\in C$ a sufficiently late full fiber through $x$ would lie in $C$. Both $x$ and $x+s_D(d_n)$ lie in that fiber, have the same zeroth coordinate, and are distinct by unboundedness. Their corrected values cannot be equal. Thus $O_D$ contains no nonempty connected open subset.

*Graph and common quotient.* If $E=(e_n)$ is an unbounded denominator sequence and $e_n\mid d_n$ for every $n$, there is a continuous homomorphism

$$f:S(D)\to S(E),\qquad (f(x))_n=(d_n/e_n)x_n.$$

The formula satisfies every coherence equation and intertwines the real flows. Hence $f$ is onto, since its compact image contains the dense flow. For $d_n=6^n$ and $e_n=2^n$ this is the map with $n$th coordinate $3^nx_n$. Its graph has full projections and is compact and connected. The shear homeomorphism $(x,y)\mapsto(x,y-f(x))$ maps it to $S(D)\times\{0\}$. A connected open neighborhood of that set inside $S(D)\times O_E$ would project to a nonempty connected open subset of $O_E$, impossible. The two solenoids are nonhomeomorphic by the classification of solenoids, [Aarts–Fokkink 1991, p. 1161](https://doi.org/10.1090/S0002-9939-1991-1042260-7), and [Hurder–Lukina 2026, §7.1, Theorem 7.5](https://doi.org/10.1017/etds.2025.10211): infinite prime multiplicities are invariants of the underlying spaces, and $3$ occurs infinitely in one presentation and not at all in the other.

For arbitrary $I$, if some pair $i,j$ has unbounded $e_n=\gcd(d_{i,n},d_{j,n})$, then $E=(e_n)$ is a denominator sequence. Define the continuous onto homomorphism

$$F:X\to S(E),\qquad F(x)=f_i(x_i)-f_j(x_j)$$

using the factor maps constructed above. It is open, since it is a quotient map from a compact group onto a Hausdorff group and saturation of any open set by its kernel is open. The closure $W$ of the simultaneous real flow $t\mapsto(s_{D_i}(t))_{i\in I}$ is compact, connected, has all projections onto, and lies in $\ker F$. If fupcon held there would be a connected open neighborhood of $W$ inside $F^{-1}(O_E)$, whose image is a nonempty connected open subset of $O_E$. This contradiction proves necessity for arbitrary products.

For two factors the same negative criterion follows from Prajs (2008), Corollaries 4.2 and 4.7: in the unbounded-common-divisor case the pair is semi-indecomposable (two disjoint subcontinua cannot both have nonempty interior). The subgroup $W$ and a translate by an element outside $\ker F$ are disjoint full-projection subcontinua, and fupcon would give connected open neighborhoods with disjoint closures. In particular this earlier theorem implies the negative answer using the graph above. The direct quotient obstruction also works in arbitrary products.

*Preparing the positive direction.* The pairwise gcd condition is equivalent to existence of $N$ such that $d_{i,n}/d_{i,N}$ and $d_{j,n}/d_{j,N}$ are coprime for every $n\ge N$. If the gcd is bounded, it stabilizes by divisibility; a common prime in those two later ratios would increase the stabilized gcd. Conversely, if the later ratios are coprime, the common divisor of the denominators divides $d_{i,N}d_{j,N}$. The prime and stationary formulations follow. For finitely many pairs we may increase $N$ and choose a single common stage.

First take $I=\{1,\ldots,r\}$. Given $M\subset O$ as in the definition, compactness gives finitely many basic open cylinders covering $M$ and contained in $O$. Express them at one sufficiently late stage to obtain an open $O_N\subset\mathbb T^r$ with $M\subset\pi_N^{-1}(O_N)\subset O$. Enlarge $N$ if necessary until all ratios $a_i(n)=d_{i,n}/d_{i,N}$ are pairwise coprime for $n\ge N$, pulling the open set back to the new stage. Since the torus is locally connected, the component $U$ of $O_N$ containing the connected set $\pi_N(M)$ is open and connected.

Set $q_n:\mathbb R^r\to\mathbb T^r$, $q_n(t)_i=t_i/a_i(n)\pmod1$. Thus $q_N$ is reduction modulo $\mathbb Z^r$. Let $x_0\in M$ and choose $t_0$ with $q_N(t_0)=\pi_Nx_0$. Let $C$ be the connected component through $t_0$ of $q_N^{-1}(U)$. It is open and $q_N(C)=U$. If $B_{N,n}$ denotes the bonding map, $q_N=B_{N,n}q_n$ and $q_n(C)$ is the connected component of $B_{N,n}^{-1}(U)$ containing $q_n(t_0)$.

Indeed, for a continuous open surjective group homomorphism $q$ from $\mathbb R^r$ onto a torus, the preimage of an open set has open connected components. Their images under $q$ are open and connected, and either disjoint or equal: if they overlap, a kernel translation carries one component onto the other because the translated components intersect. The images partition the open set into open connected sets, hence are its components. Apply this first to $q_N$ and then to $q_n$.

*Winding and stabilization.* Let $H=\{h\in\mathbb Z^r:C+h=C\}$. Its projection onto each coordinate is nonzero. Suppose instead the $i$th projection is zero. When $t,t'\in C$ have $q_N(t)=q_N(t')$, their difference belongs to $H$ by the translation argument, so $t_i=t_i'$. Thus $t_i$ descends to a well-defined real function $u_i$ on $U$; this function is continuous because $q_N|_C$ is an open surjection. Define $s_{i,N}(t)=s_{D_i}(d_{i,N}t)$. On $M$ the correction

$$x\mapsto x_i-s_{i,N}(u_i(\pi_Nx))$$

is continuous into the totally disconnected stage-$N$ kernel and therefore constant, say $z$. The range of $u_i$ on the compact $\pi_N(M)$ is bounded, so the possible $x_i$ lie in $z+s_{i,N}([-R,R])$. Injectivity of $s_{i,N}$ excludes $z+s_{i,N}(t)$ for $|t|>R$, contrary to full projection. Write the nonzero projection group as $k_i\mathbb Z$ with $k_i>0$.

Define $L_n=H+\prod_{i=1}^r a_i(n)\mathbb Z$. The Chinese remainder theorem yields the full product of coordinate residues of $H$: multiplying a vector of $H$ by an integer congruent to $1$ in a desired modulus and $0$ in all others isolates that residue, and adding such vectors realizes all coordinate choices. Consequently

$$L_n=\prod_{i=1}^r\gcd(k_i,a_i(n))\mathbb Z. \tag{1}$$

Every gcd increases in divisibility and divides $k_i$, so all stabilize at some common stage $K\ge N$, with $L_n=L_K$ for every $n\ge K$. No stationary hypothesis is needed.

*Constructing the neighborhood.* Let $s_N(t)=(s_{i,N}(t_i))_i$ and $v=x_0-s_N(t_0)$, so $\pi_N(v)=0$. Put

$$V=\{y\in X:\pi_K(y-v)\in q_K(C)\}.$$

It is open and contained in $\pi_N^{-1}(U)\subset O$. The connected set $\pi_K(M-v)$ lies in $B_{N,K}^{-1}(U)$ and contains $q_K(t_0)$, so it lies in its component $q_K(C)$; hence $M\subset V$. The set $A=v+s_N(C)$ is connected and is contained in $V$.

Given any $y\in V$ and any $n\ge K$, take $u\in C$ with $q_K(u)=\pi_K(y-v)$, and $t\in\mathbb R^r$ with $q_n(t)=\pi_n(y-v)$. Coherence implies $q_K(t)=q_K(u)$ and therefore

$$t-u\in\prod_i a_i(K)\mathbb Z\subset L_K=L_n.$$

Write $t-u=h+z'$ with $h\in H$ and $z'\in\prod_i a_i(n)\mathbb Z$. Then $u+h\in C$, $q_n(u+h)=q_n(t)$, and $v+s_N(u+h)$ lies in $A$ and agrees with $y$ at stage $n$. Every basic neighborhood contains a sufficiently late stage fiber, so $V\subset\overline A$. The intermediate set $A\subset V\subset\overline A$ is connected because $A$ is connected.

For arbitrary $I$, the compactness reduction already given by Bellamy and Łysko (§5, p. 230) applies. Finitely many basic open cylinders in $O$ cover $M$, whose union is the inverse image of an open set $O_J$ in a finite subproduct indexed by the union $J$ of their supports. The projection of $M$ there is compact, connected and full. A connected open set $V_J$ between that projection and $O_J$ exists by the finite result. Its inverse image is the product of $V_J$ and all omitted connected factors, hence the desired connected open neighborhood. The zero-factor product is a singleton and the one-factor case is immediate. $\square$

## Related work

Boroński, Illanes and Márquez (2020, arXiv-v1 Lemmas 1, 4–5 and Theorem 3) developed the covering-space and Chinese remainder mechanisms for the positive stationary case: full projections rule out a real lift of the circle coordinate, forcing nonzero loops, and repeated lifts stabilize by arithmetic. The subgroup $H$ and formula (1) organize these ideas for variable-degree inverse limits. Prajs (2008) gives the common quotient and semi-indecomposability criterion for pairs; in Prajs’s metric setting mutual aposyndesis of products with three or more solenoid factors always holds (Remark 4.3), whereas fupcon need not. No claim concerns the more general matchbox-manifold questions.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/5c9e8afa2de5dd371f3d0b4be5ba3f081eb971d5/results/analysis/bellamy-lysko-fupcon-solenoid-products/lean) verifies the actual inverse-limit groups, strip obstruction, quotient and graph, winding projection, residue stabilization and full arbitrary-product equivalence, including prime and stationary presentations. The classification is unconditional. The separate assertion of nonhomeomorphism uses only the explicit classical input that an underlying-space homeomorphism preserves all infinite prime multiplicities (Aarts–Fokkink 1991, p. 1161; Hurder–Lukina 2026, Theorem 7.5). The actual prime-$3$ distinction is checked. Signed-degree and prime-refinement presentation identifications are explained in the text, not separately formalized. See [Lean README](lean/README.md) for precise coverage and replay.

## AI Usage

OpenAI Dot developed the common-quotient obstruction and the winding-residue proof and formalized the argument in Lean. In the revised proof the winding argument uses components of Euclidean lifts rather than appealing to a general monodromy result.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical argument, scope, external input and complete dependency-ordered Lean replay. No human expert review is claimed.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/bellamy-lysko-fupcon-solenoid-products/note.pdf) used path lifting to describe the positive case. This version gives the proof by Euclidean lift components and stabilized subgroups, following the formalization; it uses the classical prime-multiplicity classification for nonhomeomorphism and makes explicit the implication from Prajs's earlier negative pair criterion. Mathematical scope is unchanged.

## References

- J. M. Aarts and R. J. Fokkink. The classification of solenoids. *Proceedings of the American Mathematical Society*, 111(4):1161–1163, 1991. [DOI](https://doi.org/10.1090/S0002-9939-1991-1042260-7).
- David P. Bellamy and Janusz M. Łysko. [Connected open neighborhoods of subcontinua of product continua with indecomposable factors](https://topology.nipissingu.ca/tp/reprints/v44/tp44020.pdf). *Topology Proceedings*, 44:223–231, 2014.
- Jan P. Boroński, Alejandro Illanes and Emanuel R. Márquez. Connected neighborhoods in Cartesian products of solenoids. *Fundamenta Mathematicae*, 248(3):309–320, 2020. [DOI](https://doi.org/10.4064/fm678-3-2019) · [arXiv:1812.02480v1](https://arxiv.org/abs/1812.02480v1).
- Steve Hurder and Olga Lukina. Type invariants for non-abelian odometers. *Ergodic Theory and Dynamical Systems*, 46(1):182–210, 2026. [DOI](https://doi.org/10.1017/etds.2025.10211).
- Alejandro Illanes. Small connected neighborhoods containing the diagonal of a product. *Topology and its Applications*, 230:506–516, 2017. [DOI](https://doi.org/10.1016/j.topol.2017.08.029).
- Janusz R. Prajs. [Mutual aposyndesis and products of solenoids](https://topology.nipissingu.ca/tp/reprints/v32/tp32027.pdf). *Topology Proceedings*, 32:339–349, 2008.
