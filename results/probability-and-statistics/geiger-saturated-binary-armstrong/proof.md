A saturated conditional independence is $X_A\perp X_B\mid X_C$ for a partition $V=A\sqcup B\sqcup C$ of the fixed variable set, with $A,B$ nonempty. The conditioning is on values with positive probability. Write $S(P)$ for the set of such statements true under a binary law $P$ (zeros permitted).

> Paraphrase of the unresolved saturated PB entries in Table 1: does there exist an Armstrong law $Q$ on the same binary variables for every nonempty family of binary laws $P_i$, with $S(Q)=\bigcap_i S(P_i)$? Equivalently, is the associated single-conclusion independence axiom system strongly complete?
>
> [Primary source](https://ftp.cs.ucla.edu/tech-report/1990-reports/900002.pdf#page=58) (Geiger, 1990, p. 47, Table 1).

# Support and a product decomposition

::: lemma
**Lemma 1**. *A binary law on $\{0,1\}^n$ satisfies all pairwise saturated statements $X_i\perp X_j\mid X_{V\setminus\{i,j\}}$ if and only if its support is a union of subcubes at mutual Hamming distance at least three, with a product law on each subcube after conditioning on that subcube.*
:::

::: proof
*Proof.* On every two-dimensional face of the binary cube the probability table has determinant zero. A nonnegative rank-one table has rectangular support: two positive opposite corners force the other two. Thus two incident edges in distinct directions force their whole square. Separate the support into Hamming-adjacency components. Different components have distance at least three, since an overlapping two-face would join them.

For one connected component and any direction $i$ of an edge in it, each vertex has its $i$-neighbor in the component. To see this, propagate from that edge along an arbitrary adjacent path. If the next edge has direction $i$, its predecessor already provides the neighbor. Otherwise square completion provides the neighbor of the next vertex. Every available direction can therefore be flipped at every vertex; the other directions are fixed. The component is a subcube.

On a component probabilities are positive. Take their logarithms. A determinant-zero two-face says that the mixed discrete second difference of the logarithm in the two free directions is zero. Consequently each first discrete difference is constant across the other free directions. Telescoping gives the logarithm as a constant plus the sum of separate coordinate terms, and normalization yields a product law on that component. Conversely, a two-face meets at most one subcube when different subcubes have distance at least three. Restriction of the product law to that face is a rank-one nonnegative table or zero. This proves all pairwise saturated statements. ◻
:::

# Four variables and the obstruction

::: theorem
**Theorem 1**. *The saturated Armstrong property for binary laws holds on any fixed ground set of size at most three and fails on every size at least four. The four-variable failure uses two laws with fair one-variable marginals.*
:::

::: proof
*Proof.* On four binary variables let $\Sigma$ consist of the six pairwise saturated statements and set $$\sigma_3: X_1\perp(X_2,X_4)\mid X_3,\qquad
 \sigma_4: X_1\perp(X_2,X_3)\mid X_4.$$ For any law satisfying $\Sigma$, the support lemma allows at most two components: three representatives at mutual distance at least three cannot exist in the four-cube. Indeed after flipping coordinates making the first $0000$, each remaining word has weight at least three, so the latter two differ in at most two positions.

If there is just one component, the law is a product and both disjuncts hold. With two subcubes, their minimum Hamming distance is the number of coordinates fixed in both with opposite fixed bits: all other coordinates can be chosen to match. At least three coordinates have opposite fixed bits, hence at least one of coordinates 3 and 4 does. Conditioning on that single coordinate selects one component; the others then have a product law. Thus $\Sigma$ implies $\sigma_3\lor\sigma_4$.

Let $B,C$ be independent fair bits and take $$P_1=\mathcal L(B,B,B,C),\qquad P_2=\mathcal L(B,B,C,B).$$ Both satisfy $\Sigma$ by the lemma. The first fails $\sigma_4$ since conditioning on $C$ leaves three copies of a nondegenerate shared bit; the second similarly fails $\sigma_3$. A law having precisely their common saturated independence statements would satisfy $\Sigma$ but fail both disjuncts, impossible. Appending independent fair bits to both witnesses lifts the obstruction to every larger ground set: a faithful law must preserve independence of the original four-variable block and the extra block, and conditioning on the extra block therefore leaves the original conditional statements unchanged.

For sharpness, the cases $n\le2$ are immediate. For $n=3$ write $C_{ij}$ for $X_i\perp X_j\mid X_k$ and $U_i$ for $X_i\perp(X_j,X_k)$. Up to symmetry these are all six nontrivial saturated statements. If $U_i$ holds, both incident $C$ statements hold. If the remaining $C$ or another $U$ holds as well, the law is a product. Thus the possible patterns either have no $U$, have exactly $U_i,C_{ij},C_{ik}$ for one $i$, or have all six.

Every pattern with no $U$ is realizable. For zero or one desired $C$ statement use a positive binary Ising law $P(x)\propto\exp(\sum_{i<j}J_{ij}x_ix_j)$ on signs $x_i\in\{-1,1\}$ with $J_{ij}=0$ at the desired $C$ statements and one elsewhere. Conditional table odds ratios are $e^{4J_{ij}}$, so these and only these $C$ statements hold; no vertex has both incident couplings zero. For exactly two desired $C_{ij},C_{ik}$ use $X_j=X_k=B$ and $X_i=B\oplus N$, where $B$ is fair and $N$ is independent with probability in $(0,1/2)$ of being one. For three desired $C$ and no $U$ take all three equal to a fair bit. For the pattern $U_i,C_{ij},C_{ik}$ take $X_i$ a fair bit independent of the shared fair bit $X_j=X_k$. For all six use independent bits. The resulting family of twelve patterns is closed under intersections. This supplies a faithful law for any nonempty family on three variables. ◻
:::

The disjunction on four variables also refutes strong completeness of sound single-conclusion saturated axioms in the sense of Geiger's Proposition 2.3. It does not refute ordinary single-conclusion completeness or general disjunctive proof systems.

# Related Work

Geiger's thesis already refutes the unrestricted binary conditional-independence Armstrong property; Table 1 separately leaves the saturated case open (Geiger 1990). The square-completion support mechanism is the binary all-coordinate case of the switchable sets studied by Swanson and Taylor (Swanson and Taylor 2013, sec. 3); the product conclusion is a log-additivity argument. The new use is the four-bit disjunction and sharp variable threshold. The marginal Armstrong question in Geiger--Paz--Pearl (Geiger, Paz, and Pearl 1991, 139) is distinct and follows from later results, notably Matúš (Matúš 1994, Theorem 2); no marginal result is claimed here. Searches through 27 December 2026 of the recent literature, Left to Solve and AI-assisted mathematics catalogues found no exact prior for the saturated disjunction and threshold in the inspected material. They do not establish priority.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the four-bit disjunction, support argument, and sharp threshold, and prepared the note. No human peer review or Lean formalization is claimed.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot review checked all support components, conditioning with zeros, the four-bit disjunction, and the twelve three-variable patterns, as well as the exact thesis formulation and related prior work.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-geiger .csl-entry}
Geiger, Dan. 1990. *Graphoids: A Qualitative Framework for Probabilistic Inference*. PhD thesis, University of California, Los Angeles. <https://ftp.cs.ucla.edu/tech-report/1990-reports/900002.pdf>.
:::

::: {#ref-geiger .csl-entry}
Geiger, Dan. 1990. "[Graphoids: A Qualitative Framework for Probabilistic Inference]{.nocase}." PhD thesis, University of California, Los Angeles. <https://ftp.cs.ucla.edu/tech-report/1990-reports/900002.pdf>.
:::

::: {#ref-gpp .csl-entry}
Geiger, Dan, Azaria Paz, and Judea Pearl. 1991. "[Axioms and Algorithms for Inferences Involving Probabilistic Independence]{.nocase}." *Information and Computation* 91 (1): 128--41. <https://doi.org/10.1016/0890-5401(91)90077-F>.
:::

::: {#ref-matus .csl-entry}
Matúš, František. 1994. "[Stochastic independence, algebraic independence and abstract connectedness]{.nocase}." *Theoretical Computer Science* 134 (2): 455--71. <https://doi.org/10.1016/0304-3975(94)90248-8>.
:::

::: {#ref-swanson .csl-entry}
Swanson, Irena, and Amelia Taylor. 2013. "[Minimal primes of ideals arising from conditional independence statements]{.nocase}." *Journal of Algebra*. <https://arxiv.org/abs/1107.5604>.
:::
:::
