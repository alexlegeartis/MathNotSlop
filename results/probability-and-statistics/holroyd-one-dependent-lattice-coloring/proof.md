# Original question

A random coloring of a graph is one-dependent if its restrictions to sets at graph distance greater than one are independent. In *Symmetrization for finitely dependent colouring*, Holroyd gave an isometry-invariant coloring of $\mathbb Z^d$ with some finite dependence range and asked:

> Does there exist an isometry-invariant $1$-dependent colouring of $\mathbb Z^2$ (or indeed of $\mathbb Z^d$ for any $d\ge2$)? *Holroyd, Open Question (1): [2023 preprint](https://arxiv.org/pdf/2305.13980#page=13) and [2024 journal](https://doi.org/10.1214/24-ECP600).*



**Theorem 1**. *Every countable simple graph of bounded degree admits a one-dependent finite proper coloring whose law is invariant under every graph automorphism. For a $D$-regular graph with $D\ge2$, the construction uses at most $4^{\binom D2}$ colors.*



# Matching edge ends locally

At every vertex, independently name the incident edges by distinct ports chosen uniformly from $1,\ldots,D$, where $D$ bounds the degree. Choose a deterministic collection of matchings of port names which covers every unordered pair exactly once. For even $D$, use the round-robin matchings on $\{\infty\}\cup\mathbb Z/(D-1)$: layer $t$ pairs $\infty$ with $t$, and every other label $u$ with $2t-u$. For odd $D$, add a dummy port and delete it from these matchings.

In each layer, group the edge ends at every vertex according to that layer’s pairs, leaving unmatched ends as singleton groups. Form an auxiliary graph whose vertices are these groups, joining them through the original edges. Each auxiliary vertex has degree at most two, and the graph is simple because the original graph is simple. Its components are paths (possibly infinite) or finite cycles of length at least three. An auxiliary component can visit more than one group at an original vertex; those are distinct auxiliary vertices.

Conditionally on the ports, color every auxiliary component independently, also independently across layers. Use the stationary reflection-invariant one-dependent proper 4-coloring of the line (Holroyd and Liggett 2016) restricted to each path. For each cycle use the rotation- and reflection-invariant one-dependent proper 4-coloring of Holroyd, Hutchcroft and Levy (Holroyd, Hutchcroft, and Levy 2018, Theorem 1). The crucial point is that every proper contiguous arc of their cycle has exactly the same law as the corresponding interval on the line. In fact their Lemma 6 for $k=1,q=4$, after normalization, gives this for a cycle with one vertex omitted, and taking marginals gives it for every shorter arc. Thus conditional sampling requires no choice of orientation, even on a finite path.

# Independence and properness

For any finite set $A$ of original vertices, the induced auxiliary graph on all groups above $A$ is determined by the ports at $A$ alone. Indeed, each of its edges comes from an original edge with both endpoints in $A$. Within any ambient auxiliary path or cycle, the selected groups form contiguous runs, or an entire cycle. Distinct runs are separated by distance greater than one in the ambient component, so their colors are independent. The colors on a run have the same line law regardless of whether the ambient component is a path or cycle. A full cycle, if selected, is already visible in the induced auxiliary graph, and its own law depends only on its length. Therefore the conditional joint law of the colors above $A$ depends only on the ports at $A$, not on how the runs are joined outside $A$.

Now take finite sets $A,B$ at original graph distance greater than one. Their auxiliary sets are also separated by distance greater than one, because every auxiliary edge comes from an original edge. Hence their colors are conditionally independent. The conditional laws just proved depend on disjoint collections of independent ports, so the colors above $A$ and $B$ are unconditionally independent. The extension to infinite sets follows from finite cylinders. Independently named ports and the intrinsic component laws give automorphism invariance.

At a $D$-regular vertex, use as the final color the tuple indexed by unordered pairs of ports: its $\{i,j\}$-coordinate is the auxiliary color of that pair’s group in its unique layer. At a smaller-degree vertex, include the mask of present ports and a special symbol for any absent pair.

Consider an original edge with endpoint port labels $i,j$. If the endpoint masks differ, the final colors differ. If the masks agree and $i\ne j$, use coordinate $\{i,j\}$. In this layer its two groups are joined by the edge and hence receive distinct colors. If $i=j$, use $\{i,k\}$ for any second port $k$ in the common mask, with the same conclusion. If both endpoints have degree one the edge is an isolated two-vertex component, which can be independently colored by a uniformly random ordering of two colors in a separate palette. Isolated vertices need only one color. This proves properness and the palette bound.

For $\mathbb Z^d$ this gives a one-dependent isometry-invariant coloring with at most $4^{d(2d-1)}$ colors. Neither this bound nor the claimed dependence requires a finitary factor on the lattice.

# Exponentially finitary one-dependence on regular trees

On a tree, following paired edge ends gives nonbacktracking paths and cannot form cycles. There is an isometry-equivariant, exponentially finitary one-dependent 5-coloring of the line (Holroyd, Hutchcroft, and Levy 2020; Holroyd 2024). To apply it, store independent uniform marks at each original vertex for all its auxiliary groups, as well as independent infinite padding sequences for possible path endpoints. These can be preassigned to all possible local groups. Conditionally on the ports, the marks along any auxiliary path are i.i.d. Extend a finite or one-sided path to a line with the independent padding at its endpoints. The line factor commutes with reflection, so it requires no equivariant choice of one of the two ends of a path.

The conditional path laws are the same line restrictions as before, so the local conditional independence argument is unchanged. To find a color, follow each relevant path for its line coding radius, using the locally stored padding when an endpoint is reached. Every accessed vertex is within this radius in the original tree. Conditionally on the ports the line inputs are i.i.d., so a finite union bound gives an exponential tail for the tree coding radius. This produces an automorphism-equivariant exponentially finitary one-dependent proper coloring on the $D$-regular tree with at most $5^{\binom D2}$ colors.

# Related work and scope

Holroyd (Holroyd 2024) resolved the earlier lattice question of finite dependence and asked for dependence one. Timár (Timár 2026) obtained invariant two-dependent colorings of unimodular transitive bounded-degree graphs, and separately finitary colorings of higher dependence. An independent tensor construction already gives invariant one-dependent colorings of regular trees, with additional color-permutation symmetry (“Symmetric One-Dependent Colorings of Regular Trees” 2026). The tree result here adds the exponentially finitary coding, without asserting that symmetry. We make no claim about the minimum palette or an exponentially finitary lattice coding with dependence one.

#### AI Usage.

OpenAI Dot developed the local port-pairing construction, identified the exact cycle-to-line marginal identity needed for its independence, and extended the tree construction using finitary line codings and endpoint padding. No simulation or formal proof checker was used.

#### AI Reviewers.

An independent OpenAI review checked the exact original lattice question and later scope, the cycle-to-line marginal identity, conditional independence for arbitrary separated sets, the edge comparison, and the tree coding-radius argument.





Holroyd, Alexander E. 2024. “Symmetrization for Finitely Dependent Colouring.” *Electronic Communications in Probability* 29: 1–14. <https://doi.org/10.1214/24-ECP600>.





Holroyd, Alexander E., Tom Hutchcroft, and Avi Levy. 2018. “Finitely Dependent Cycle Coloring.” *Electronic Communications in Probability*. <https://doi.org/10.1214/18-ECP118>.





———. 2020. “Mallows Permutations and Finite Dependence.” *The Annals of Probability* 48 (1): 343–79. <https://doi.org/10.1214/19-AOP1363>.





Holroyd, Alexander E., and Thomas M. Liggett. 2016. “Finitely Dependent Coloring.” *Forum of Mathematics, Pi* 4: e9. <https://doi.org/10.1017/fmp.2016.7>.





“Symmetric One-Dependent Colorings of Regular Trees.” 2026. Clopen submission v1, OP-00768. <https://clopen.solutions/submissions/aim-paper-main-16/v1/>.





Timár, Ádám. 2026. “Finitely Dependent Random Colorings of Bounded Degree Graphs.” *Annales de l’Institut Henri Poincaré, Probabilités Et Statistiques*. <https://doi.org/10.1214/26-AIHP1653>.




