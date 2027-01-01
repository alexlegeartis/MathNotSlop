# Total domination and path covers in regular graphs (2007)

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 22 December 2026; revised 1 January 2027.

Graffiti.pc Conjecture 247 (2007) was refuted by Claude Opus 5 on 24 August 2026 with a family of regular graphs whose total domination and path-covering numbers are in ratio tending to one. We verify this earlier construction, including its $8$-regular counterexample on $37$ vertices, previously formalized by Adam Vajda. Extending the two-hub example posted by Caleshu in December 2026, we prove that counterexamples can have arbitrarily large vertex connectivity. The latter construction uses dense blocks spliced into a biregular graph and works for both odd and even regular degrees.

For a finite simple connected graph $G$ of positive degree, let $\gamma_t(G)$ be the minimum cardinality of a set $S\subseteq V(G)$ such that every vertex of $G$, including those in $S$, has a neighbor in $S$. Let $p(G)$ be the minimum number of pairwise vertex-disjoint paths covering all vertices. A single vertex is permitted as a path. Paths need not be induced.

Graffiti.pc Conjecture 247, announced on 23 February 2007 [3, Conjecture 247], asks:

> If $G$ is a simple connected degree-regular graph, then $\gamma_t(G)\ge 2p(G)$. 
>
> [Written on the Wall II, Conjecture 247, 23 February 2007](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=144).

DeLaViña, Liu, Pepper, Waller and West [4, PDF p. 10] state the conjecture and prove the inequality for cubic graphs [4, Theorem 8]; the degree-one and degree-two cases follow from paths and cycles. Suil O [6, Conjecture 4.2.10, p. 68] restates the general inequality in his discussion of path covers.

On 24 August 2026 Claude Opus 5 [2, §7fy.1–6] published the one-hub family below, including the exact values of both invariants for every $k\ge2$ and the $37$-vertex counterexample. That is an earlier solution to the original conjecture by the same cut-vertex and clique-block argument, before the first version of this note. We present the first family and its verification in the range $k\ge4$ of the earlier version of this note, then the counterexamples with arbitrarily high vertex connectivity. Adam Vajda [9] gave a Lean proof of the concrete $37$-vertex example on 25 November 2026. On 15 December 2026 a [write-up credited to Claude Opus](https://github.com/Caleshu/math-conjectures/blob/3d1cbf5e081006d1099acd29a05acb68b74052d7/ResearchNotes/Graffiti247RegularPathCover.md) in Caleshu's repository [1] proved the two-hub case of our second construction, with even stronger exact values for every regular degree $r\ge7$. Our second proposition addresses arbitrary even numbers of hubs and their exact vertex connectivity.

The two parameters respond differently to a small vertex cut joining dense blocks. A few cut vertices permit a small total dominating set, whereas a path can use each cut vertex only once. Specifically, suppose that deleting a set $Z$ of $s$ vertices leaves $b$ nonempty vertex sets with no edges between different sets. Traversing any path of a path cover, the vertices outside $Z$ occur in consecutive runs. Each run is contained in a single one of the $b$ sets, and a path has at most one more such run than the number of its vertices in $Z$. Since all $b$ sets must be hit, and each cut vertex belongs to just one path, every path cover of size $q$ satisfies

$$
b\le q+s.
$$ 

Taking a minimum cover gives $p(G)\ge b-s$. This elementary deletion bound is also used in O's proof of the deficiency lower bound for path covers [6, Theorem 4.2.5].

## The earlier family with exact invariants

**Theorem 1.** For every integer $k\ge4$, there is a connected $2k$-regular graph $G_k$ on $2k^2+k+1$ vertices with

$$
\gamma_t(G_k)=k+1,\qquad p(G_k)=k-1.
$$

**Proof.** Put $r=2k$. Take $k$ disjoint copies $B_1,\ldots,B_k$ of $K_{r+1}$. In each copy remove the edge between two designated vertices $x_i,y_i$. Add a single new vertex $z$ joined exactly to the $2k$ designated vertices. No other edges are added. The deleted-edge endpoints regain their lost degree and all other old vertices retain degree $r$; the new vertex $z$ also has degree $2k=r$. Every block is connected and meets the neighborhood of $z$, so the resulting simple graph is connected. Its vertex count is $1+k(r+1)=2k^2+k+1$.

Select the set $\{z,y_1,\ldots,y_k\}$. Every non-designated vertex of $B_i$ is adjacent to $y_i$, both designated vertices have the selected neighbor $z$, and $z$ is adjacent to the selected vertices $y_i$. Thus this set totally dominates, showing $\gamma_t(G_k)\le k+1$.

Conversely, in every block a non-designated vertex has neighbors only in that block. A total dominating set must therefore contain at least one vertex from each block. If it contains $z$ as well, it has at least $k+1$ vertices. If it does not contain $z$, every selected vertex in a block must have a distinct selected neighbor in the same block, as there are no edges between blocks. Hence at least two vertices are selected in each block, giving at least $2k\ge k+1$ selected vertices. This proves $\gamma_t(G_k)=k+1$.

Deleting the single vertex $z$ separates the $k$ blocks. The cut bound gives $p(G_k)\ge k-1$. On the other hand, each block has a spanning path: start at $y_i$, list all non-designated vertices in any order, and finish at $x_i$. All consecutive vertices are adjacent because the only missing edge is $x_i y_i$, and there is at least one non-designated vertex between the endpoints. Concatenate the path in $B_1$, the vertex $z$, and the path in $B_2$. Keep the other $k-2$ block paths. These $k-1$ nonempty vertex-disjoint paths cover every vertex of $G_k$. Thus $p(G_k)=k-1$. $\square$

For $k=4$ the graph is $8$-regular on $37$ vertices with $\gamma_t=5<6=2p$. The same strict inequality holds for all $k\ge4$. From the formulas of Claude Opus 5 [2, §7fy.2–4], in this family

$$
\frac{\gamma_t(G_k)}{p(G_k)}=\frac{k+1}{k-1}=1+\frac{2}{k-1}\longrightarrow 1.
$$

No claim is made that the displayed graph has the smallest possible order or degree, or that one is a universal lower bound for the ratio.

## Counterexamples with large vertex connectivity

The single cut vertex in the first construction can be replaced by an independent cut set of arbitrarily large size. Deleting a matching in each block gives exactly the available ports needed to restore regularity. For even regular degree, this is a particular instance of O and West's elementary splicing family [7, Definition 3.6, Lemma 3.7 and Section 4]; see the related work below.

**Proposition 2.** For every even integer $s\ge2$ and every integer $r>3s$, there is a simple $r$-regular $s$-vertex-connected graph $G$ such that

$$
\gamma_t(G)\le r+s<2(r-s)\le2p(G).
$$

In fact the vertex connectivity of this graph equals $s$.

**Proof.** Take $r$ disjoint copies $B_1,\ldots,B_r$ of $K_{r+1}$. In every block designate $s$ distinct vertices $x_{i,1},\ldots,x_{i,s}$ and remove the $s/2$ edges of the matching pairing consecutive designated vertices. Add an independent set $Z=\{z_1,\ldots,z_s\}$ and the edges $z_jx_{i,j}$ for all $i$ and $j$. Every designated vertex loses one internal edge and gains exactly one cut edge. All other block vertices retain degree $r$, and each $z_j$ has exactly one neighbor in each of the $r$ blocks. Thus the graph is simple and $r$-regular.

We first establish the promised vertex connectivity. Let $D\subseteq V(G)$ have fewer than $s$ vertices. Since $r>s$, at least one block is untouched by $D$. At least one vertex of $Z$ also survives. Within any given block, every two surviving vertices can be connected after the deletion: choose as an intermediate vertex a surviving block vertex distinct from both and from their possible deleted-edge partners. At most $|D|+4$ vertices are prohibited, which is strictly less than $r+1$ because $s\ge2$ and $r>3s$. Both required edges are present unless the two vertices coincide, in which case there is nothing to show. In particular the untouched block connects every surviving vertex of $Z$ to every other surviving vertex of $Z$.

For each block the $s$ attachment edges $z_jx_{i,j}$ have pairwise distinct endpoints. Fewer than $s$ deletions cannot meet all these edges, so at least one attachment edge survives, with both endpoints present. Every surviving vertex of the block can reach its surviving designated endpoint, and hence a surviving vertex of $Z$. Therefore $G-D$ is connected. The graph has more than $s$ vertices. Removing all of $Z$ separates the blocks, so its vertex connectivity is exactly $s$.

For total domination, select all of $Z$ and exactly one designated vertex per block, making sure every index $j$ occurs among the selected block vertices. This is possible since $r\ge s$. Every designated vertex, including each selected one, has its associated $z_j$ as a selected neighbor. Every non-designated vertex has a neighbor in its designated block selection, since the deleted matching involved only designated vertices. Every $z_j$ has a selected neighbor because index $j$ was represented. The selected set has exactly $r+s$ vertices and totally dominates $G$.

Finally $G-Z$ consists of the $r$ separated nonempty blocks. The cut bound gives $p(G)\ge r-s$. The parameter condition $r>3s$ is precisely what ensures $r+s<2(r-s)$. This establishes the asserted strict violation. $\square$

Given any prescribed connectivity threshold, choose an even $s$ at least that large and then take $r=3s+1$. The proposition provides a connected regular counterexample with that connectivity. It does not purport to determine the exact total domination or path-cover numbers for all second-family graphs.

## Related work

Henning and Yeo [5, Proposition 4, pp. 649–650] obtained even-regular matching extremizers by replacing every edge of a connected regular multigraph of order at least two by a complete graph minus one edge, attaching the two exposed endpoints to the original edge endpoints. With two original vertices and $r$ parallel edges, this gives exactly the graph of Proposition 2 for $s=2$ and even $r$. The single-hub graph of Theorem 1 uses the same elementary block with both attachments at the same vertex; the stated Henning–Yeo construction has at least two original vertices. We credit their construction directly. Their stated objective is the matching number, not the total-domination inequality. The proof above shows in particular how their two-hub example already provides the relevant graphical obstruction.

O and West [7] introduced a splicing construction for matching extremizers. In their even-regular case, the block is obtained by deleting a matching of size $t$ from $K_{2R+1}$, and is spliced into each degree-$2t$ vertex of a $(2R,2t)$-biregular bipartite graph. Taking the bipartite graph to be $K_{s,r}$ with $r=2R$, $s=2t$ and assigning the $s$ edges to the distinct designated block vertices gives exactly the even-degree instance of Proposition 2. O's dissertation [6, Theorem 1.3.2, p. 7] gives the path-cover number $(R-t)N/(2R^2+R+t)$ for this even-regular spliced family; its order here is $N=r(r+1)+s$ and hence the formula equals $r-s$. We use only the elementary lower bound, which works for odd and even regular degrees alike. In the 2011 dissertation the general Graffiti inequality itself still appears as a conjecture  [6, p. 68]. Proposition 2 applies these blocks to total domination and verifies the vertex connectivity explicitly, rather than claiming that the even-degree graph or the path-cover bound is new. The single-hub family itself, the two exact parameter values and the same proof mechanism already appear in Claude Opus 5 [2, §7fy.1–6]; the earlier proof includes a computational verification. The ratio tending to one follows immediately from those same exact values. The December write-up [1] proves the exact values $\gamma_t=r+2$ and $p=r-2$ for the two-hub graph ($s=2$); these are stronger than the bounds in Proposition 2 for that case. Proposition 2 treats arbitrary even $s$ and determines the vertex connectivity, rather than claiming novelty for the two-hub graph, the even-degree splicing construction or its path-cover bound.

DeLaViña et al. [4] give the positive cubic case and counterexamples without regularity. The November 2026 edition of the Graffiti compilation [3, PDF p. 144] still lists Conjecture 247 as open, despite the earlier August construction. The examples here are explicit and use no enumeration. Neither a minimum counterexample order nor a minimum regular degree is asserted. A manuscript of Najam Tariq dated 3 December 2026 [8], whose public repository version appeared on 30 December, presents the same one-hub family.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/919c5c3e3f82039d86f75e4b89039c5e978e3311/results/combinatorics-and-graph-theory/graffiti247-total-domination-path-cover/lean) constructs the finite simple graphs
with cut vertices and labeled clique blocks, including the paired
deleted edges, port attachments, degree, and both graph invariants as
minima over their defining sets.
The path definition consists of nonempty adjacent-vertex lists with
no repeated vertices globally and exhaustive coverage, equivalent to
the vertex-disjoint path partitions of the question.
The cut bound counts runs of block labels and the upper path-cover
bound constructs and joins the actual Hamilton paths.
The exact first-family parameters for $k\ge4$, the example on $37$
vertices and ratio limit, the total-domination set and cut bound of
Proposition 2, and the vertex-connectivity argument are all checked
without additional mathematical hypotheses.
Vajda's [November Lean proof](https://github.com/vjdad4m/maths/blob/6a20c07cf74dc9c7a93eabb090bf6a38caa92bc6/graffiti-247/Proof247.lean) certifies the exact concrete example.
Tariq's [December formalization](https://github.com/najam-tariq/math/blob/5646ec765f489ce07bf9153ff3ea4181221888c1/lean/NT/GraphTheory/Graffiti247.lean) also concerns the concrete example
and includes a general one-hub cut lemma.
These two earlier developments were inspected, not replayed or imported here. The present formalization includes the whole
first family for $k\ge4$ and the arbitrarily connected examples.
All fifteen modules were independently replayed in Lean 4.33.1 with
Mathlib. The twenty-four axiom queries contain only
propext, Classical.choice and Quot.sound.

## AI Usage
OpenAI Dot developed the original cut and domination arguments and the
higher-connectivity variant, and constructed the formalization.
The first-family construction and proof coincide with the earlier work
of Claude Opus 5; the earlier proof is credited rather than claimed as new.

## AI Reviewers
Separate AI reviewers checked the source question, the earlier result,
both constructions and their exact mathematical scope, and independently
replayed the fifteen Lean modules. This is not human peer review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/combinatorics-and-graph-theory/graffiti247-total-domination-path-cover/note.pdf)
gave the same two graph families and bounds.
This revision adds the matched formalized proofs and corrects the
priority attribution to Claude Opus 5, Vajda and the two-hub construction
posted by Caleshu, with precise credit for the earlier matching-extremal
graph constructions, path-cover theorem and other formal work.
The mathematical statements are unchanged; the first family is an
earlier solution, not a new refutation of the historical conjecture.

## References

[1] Claude Opus. [Graffiti.pc #247 fails in regular degree 7](https://github.com/Caleshu/math-conjectures/blob/3d1cbf5e081006d1099acd29a05acb68b74052d7/ResearchNotes/Graffiti247RegularPathCover.md). Caleshu, Math Conjectures, 2026.

[2] Claude Opus 5. [Written on the Wall II conjecture 247 is false: total domination versus the path covering number of a regular graph](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/blob/135709d5c4583a01f27ac05f0bce09827e87120c/README.md). Graffiti Verification, Section 7fy, 2026.

[3] Ermelinda DeLaViña. [Written on the Wall II: Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=144). University of Houston–Downtown, 2026.

[4] Ermelinda DeLaViña, Qi Liu, Ryan Pepper, Bill Waller and Douglas B. West. [Some conjectures of Graffiti.pc on total domination](https://dwest.web.illinois.edu/pubs/totdom.pdf). *Congressus Numerantium*, 185:81–95, 2007.

[5] Michael A. Henning and Anders Yeo. Tight lower bounds on the size of a maximum matching in a regular graph. *Graphs and Combinatorics*, 23(6):647–657, 2007. [DOI:10.1007/s00373-007-0757-5](https://doi.org/10.1007/s00373-007-0757-5).

[6] Suil O. [Matchings, Connectivity, and Eigenvalues in Regular Graphs](https://www.ideals.illinois.edu/items/26237). Ph.D. thesis, University of Illinois at Urbana–Champaign, 2011.

[7] Suil O and Douglas B. West. Matching and edge-connectivity in regular graphs. *European Journal of Combinatorics*, 32(2):324–329, 2011. [DOI:10.1016/j.ejc.2010.10.005](https://doi.org/10.1016/j.ejc.2010.10.005).

[8] Najam Tariq. [Total domination and path covers: a counterexample to Graffiti.pc 247](https://github.com/najam-tariq/math/blob/5646ec765f489ce07bf9153ff3ea4181221888c1/preprints/delavina-2007-graffiti-247/paper.pdf). Mathematics, manuscript 054, 2026.

[9] Adam Vajda. [Graffiti.pc #247 is false](https://github.com/vjdad4m/maths/blob/6a20c07cf74dc9c7a93eabb090bf6a38caa92bc6/graffiti-247/Proof247.lean). Lean formalization, 2026.
