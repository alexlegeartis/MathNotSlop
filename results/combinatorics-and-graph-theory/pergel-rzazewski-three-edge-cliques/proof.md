# Four grid edges can be necessary to cover a clique of two-bend paths (2017)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

Eleven simple paths in a $4\times4$ grid, each with exactly two bends, form a pairwise edge-intersecting family that cannot be covered by three grid edges. Four grid edges suffice. This gives a negative answer to the explicit three-edge-clique sufficiency question posed by Pergel and Rzążewski in 2017. The example is certified by its incidence sets and a four-case covering argument.

## Original question and theorem

In an edge-intersection graph of paths on a grid (EPG graph), a vertex is represented by a simple axis-parallel grid path; two vertices are adjacent exactly when their paths have a grid edge in common. A bend is a change between horizontal and vertical directions. An edge-clique is a set of vertices whose paths contain a common grid edge. Covering a clique by edge-cliques is thus equivalent to choosing a set of grid edges meeting every path of that clique, in the given representation.

Pergel and Rzążewski pose the general extremal question about the number of such edges for paths with at most $k$ bends, and then ask separately ([2017, §5, Problem 2, p. 21](https://arxiv.org/pdf/1711.05096v1#page=21); journal version, p. 115):

> It would be interesting to know if three edge-cliques are always enough.

The preceding sentence specifically concerns two-bend paths. Their §2, Figure 1 already shows that two edge-cliques do not always suffice. The 2017 article extends a 2016 conference paper; the three-edge question is explicitly present in the 2017 version.

**Theorem.** There is a family of eleven simple axis-parallel grid paths in $\{0,1,2,3\}^2$, each having exactly two bends, such that every pair shares a grid edge. The least number of grid edges meeting all eleven paths is four.

## Proof

Denote by $h_{ij}$ the edge joining $(i,j)$ to $(i+1,j)$, and by $v_{ij}$ the edge joining $(i,j)$ to $(i,j+1)$. Each row in the following table specifies a path by its ordered sequence of endpoint, first bend, second bend and endpoint. Consecutive listed points are joined by the straight horizontal or vertical grid segment, including all its unit edges.

| Path | Ordered points | Unit edges |
|---|---|---|
| A | (0,3), (0,1), (2,1), (2,0) | v01 v02 h01 h11 v20 |
| B | (0,2), (0,1), (2,1), (2,2) | v01 h01 h11 v21 |
| C | (2,1), (1,1), (1,3), (3,3) | h11 v11 v12 h13 h23 |
| D | (0,1), (0,3), (2,3), (2,0) | v01 v02 h03 h13 v20 v21 v22 |
| E | (1,2), (1,0), (2,0), (2,2) | v10 v11 h10 v20 v21 |
| F | (0,2), (0,0), (1,0), (1,2) | v00 v01 h00 v10 v11 |
| G | (0,0), (0,1), (2,1), (2,0) | v00 h01 h11 v20 |
| H | (0,0), (2,0), (2,3), (3,3) | h00 h10 v20 v21 v22 h23 |
| I | (2,0), (0,0), (0,3), (3,3) | h00 h10 v00 v01 v02 h03 h13 h23 |
| J | (0,1), (1,1), (1,3), (3,3) | h01 v11 v12 h13 h23 |
| K | (0,0), (0,1), (2,1), (2,3) | v00 h01 h11 v21 v22 |

The outer straight segments of each path lie on distinct parallel lines; their perpendicular middle segment connects them, and each of the three segments has positive length. Hence every listed path is simple and has exactly two bends.

The incidence sets of all sixteen grid edges used by at least one path are as follows. A string of letters denotes the set of paths containing the edge.

| Edge | Incidence set |
|---|---|
| v01 | ABDFI |
| v02 | ADI |
| h01 | ABGJK |
| h11 | ABCGK |
| v20 | ADEGH |
| v21 | BDEHK |
| v11 | CEFJ |
| v12 | CJ |
| h13 | CDIJ |
| h23 | CHIJ |
| h03 | DI |
| v22 | DHK |
| v10 | EF |
| h10 | EHI |
| v00 | FGIK |
| h00 | FHI |

The table follows directly from the ordered endpoints. For each of the eleven letters, the union of the incidence sets containing that letter is the entire set ABCDEFGHIJK. For additional explicit verification, the following lists the union of sets containing each letter, restricted to later letters in alphabetic order:

A: BCDEFGHIJK; B: CDEFGHIJK; C: DEFGHIJK; D: EFGHIJK; E: FGHIJK; F: GHIJK; G: HIJK; H: IJK; I: JK; J: K.

Thus every two different paths have a common grid edge, and their EPG graph is the complete graph on eleven vertices.

To prove no three edge-cliques cover the whole clique, it suffices to consider the inclusion-maximal incidence sets in the table: every other incidence set is contained in one of these, and edges not used by a path give the empty set. These eleven maximal sets are

ABDFI, ABGJK, ABCGK, ADEGH, BDEHK, CEFJ, CDIJ, CHIJ, EHI, FGIK, FHI.

For example, the omitted ADI lies in ABDFI, CJ in CEFJ, DI in ABDFI, DHK in BDEHK, and EF in CEFJ. Replacing a selected edge by an edge whose incidence set contains its incidence set cannot destroy coverage. Any proposed three-edge cover therefore has a member from the first four maximal sets, which are exactly the maximal sets containing A.

Each possible first set covers five letters, leaving six. The following table lists the distinct intersections of cardinality three of the other incidence sets with the six remaining letters. Smaller intersections cannot suffice together with a second remaining intersection because every intersection with the remaining set has cardinality at most three.

| Chosen maximal incidence set covering A | Remaining six | Available three-letter intersections |
|---|---|---|
| ABDFI | CEGHJK | GJK, CGK, EGH, EHK, CEJ, CHJ |
| ABGJK | CDEFHI | DFI, DEH, CEF, CDI, CHI, EHI, FHI |
| ABCGK | DEFHIJ | DFI, DEH, EFJ, DIJ, HIJ, EHI, FHI |
| ADEGH | BCFIJK | BFI, BJK, BCK, CFJ, CIJ, FIK |

In each row, no two listed triples are complementary in the remaining six-element set. Explicitly, the respective lists of complements are:

* first row: CEH, EHJ, CJK, CGJ, GHK, EGK;
* second row: CEH, CFI, DHI, EFH, DEF, CDF, CDE;
* third row: EHJ, FIJ, DHI, EFH, DEF, DFJ, DEJ;
* fourth row: CJK, CFI, FIJ, BIK, BFK, BCJ.

They are disjoint from the corresponding available triple lists. Therefore in none of the four cases can two additional incidence sets cover the six remaining letters. This proves that three grid edges cannot meet the entire family; the conclusion also excludes fewer than three edges.

On the other hand, the edges $v_{01},h_{01},v_{11},v_{20}$ have incidence sets ABDFI, ABGJK, CEFJ, ADEGH respectively. Their union is ABCDEFGHIJK. Thus exactly four grid edges are necessary and sufficient for this representation. Since the graph consists of these eleven vertices alone and is complete, the clique under consideration is maximal. This proves the theorem.

## Related work and scope

Golumbic, Lipshteyn and Stern [3] proved that a clique in a one-bend representation is either an edge-clique or a claw-clique. In particular two grid edges suffice in that setting. Pergel and Rzążewski [1, §2, Figure 1] exhibited a two-bend clique not coverable by two edge-cliques. Bousquet and Heinrich [4] subsequently gave a polynomial-time maximum clique algorithm for a supplied two-bend representation, using typed intervals and graph joins rather than a bound on the number of grid edges needed to hit each clique. Sun, Xu and Yang [5] study recognition and maximum-clique complexity for higher bend counts. These algorithmic results address different questions from the present geometric covering problem. The counterexample above is specific to its representation: the complete graph itself can of course be represented by paths all sharing a single grid edge. No exact value of $c(2)$ or the general extremal function $c(k)$ is claimed.

## References

1. M. Pergel and P. Rzążewski, *On edge intersection graphs of paths with 2 bends*, Discrete Applied Mathematics 226 (2017), 106–116. [DOI](https://doi.org/10.1016/j.dam.2017.04.023); [arXiv:1711.05096v1](https://arxiv.org/pdf/1711.05096v1).
2. M. Pergel and P. Rzążewski, *On Edge Intersection Graphs of Paths with 2 Bends*, WG 2016, LNCS 9941, 207–219. [DOI](https://doi.org/10.1007/978-3-662-53536-3_18).
3. M. C. Golumbic, M. Lipshteyn and M. Stern, *Edge intersection graphs of single bend paths on a grid*, Networks 54 (2009), 130–138. [DOI](https://doi.org/10.1002/net.20305).
4. N. Bousquet and M. Heinrich, *Computing maximum cliques in $B_2$-EPG graphs*, WG 2017, LNCS 10520, 140–152. [DOI](https://doi.org/10.1007/978-3-319-68705-6_11); [arXiv:1706.06685](https://arxiv.org/abs/1706.06685).
5. B. Sun, S.-J. Xu and Y. Yang, *Recognizing $B_k$-EPG graphs and bipartite $d$-interval graphs*, 2026. [arXiv:2612.25918](https://arxiv.org/abs/2612.25918).

## AI Usage

OpenAI Dot developed the counterexample, proof, and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, the mathematical proof, and related literature.
