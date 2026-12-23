# Original questions

At SoCG 1998, O’Rourke asked for conditions on three shapes to be shadows of a single connected solid, and for classes of shapes for which any three are mutually realizable. He then asked for a higher-dimensional extension, specifically:

> Can the letters J O S E P H be realized as the six 2-dimensional shadows of a 4-dimensional object? *[Agarwal and O’Rourke (1998), O’Rourke’s second question, PDF p. 2](https://arxiv.org/pdf/cs/9808008#page=2)*

The question illustrates orthogonally polygonal letters without prescribing a font (Agarwal and O’Rourke 1998). We use block letters and the six coordinate planes.

# The four-dimensional construction

In plane $ij$, $i<j$, read the $i$th coordinate as the column (left to right) and the $j$th as the row (top to bottom). The following glyphs specify unions of *closed* unit squares, indexed from zero.

```text
12 J     13 O     14 S     23 E     24 P     34 H
#####    #####    #####    #####    #####    #...#
....#    #...#    #....    #....    #...#    #...#
....#    #...#    #####    ####.    #####    #####
#...#    #...#    ....#    #....    #....    #...#
#####    #####    #####    #####    #....    #...#
```





Write $A_{ij}$ for the set of occupied pairs of indices in plane $ij$. Retain a tuple $w\in\{0,1,2,3,4\}^4$ if $(w_i,w_j)\in A_{ij}$ for all six pairs and $w\ne(0,3,2,2)$. Put $$K=\bigcup_{\text{retained }w}\ \prod_{i=1}^{4}[w_i,w_i+1].$$ The following finite test certifies the construction. Iterate through all $625$ tuples; among those satisfying all six pair tests there are $82$. Search from $0000$ by adding or subtracting $1$ in a single position and keeping only tuples passing the pair tests. The search reaches $81$ tuples; its complement is just $0322$. The six sets of projected pairs among the reached tuples equal the given masks, with cardinalities $14,16,17,16,14,13$. These checks are reproduced by the accompanying `verify.py`, using only integer tuples.

Face adjacency of the selected boxes implies connected interior: two adjacent box interiors can be joined through the relative interior of their shared facet, and any interior point of their union lies arbitrarily near a box interior in its own open component. Orthogonal projection of an individual closed box is its closed coordinate square, so the pair coverage is equality of the actual planar shadows, not just of their pixel centers. Thus $K$ is a compact solid with connected interior. We do not assert that its boundary is a manifold, or that arbitrary versions of the six glyphs are compatible.

# The connected-solid criterion

For compact prescribed shadows $S_{ij}$ in the coordinate planes of $\mathbb R^d$, let $$V=\bigcap_{i<j}\pi_{ij}^{-1}(S_{ij}).$$ Call a set a solid if it is nonempty, compact and equal to the closure of its interior. A solid with connected interior and exactly these shadows exists if and only if a connected component $C$ of $\operatorname{int}V$ satisfies $$\pi_{ij}(\overline C)=S_{ij}\qquad(1\le i<j\le d).$$ Any solution lies in $V$, so its interior lies in one $C$, and the solution lies in $\overline C$. This proves necessity. Conversely $\overline C\subseteq V$ and $\operatorname{int}\overline C=C$: another component of the open set $\operatorname{int}V$ is open and disjoint from $C$. Thus $\overline C$ is itself a solution.

For rectilinear polygons this is a finite test. Form the grid from all coordinates of boundary vertices and retain each full-dimensional box whose projected pair rectangles are all present. Facet-adjacent components of these boxes give exactly the components of $\operatorname{int}V$: every interior point lies in the closed star of only retained incident boxes, and these boxes are joined by facets within that star. The assignment to a graph component is therefore locally constant in $\operatorname{int}V$. Conversely shared facets connect box interiors, and each component closure is the union of its boxes. If only the closed solid, rather than its interior, must be connected, use adjacency by any nonempty box intersection. Indeed every solid lies in $\overline{\operatorname{int}V}$, the union of all retained closed boxes, whose components are computed by this weaker adjacency and are themselves solids.

There is also a simple mutually realizable class for every $d$. Take all compact plane sets $S\subset[-1,1]^2$ equal to the closure of their interiors, star-shaped about $0$, and containing the open horizontal and vertical axis intervals of the square in their interiors. For any assignment of such sets to the coordinate planes, $V$ and $\operatorname{int}V$ are star-shaped about $0$, since contraction about $0$ sends every sufficiently small ball in $V$ to a ball in $V$. Given an interior point of one prescribed shadow, fill in all other coordinates with zero; every other pair is then an interior point of its shadow. Therefore $\overline{\operatorname{int}V}$ projects onto each full $S_{ij}$. The class includes convex bodies touching the square at all four side midpoints with $0$ in the interior, and nonconvex crosses.

# Related work

The intersection of back-projected silhouettes is the standard visual-hull construction (Laurentini 1994). Trager, Hebert and Ponce treat calibrated silhouette consistency by reprojection (Trager, Hebert, and Ponce 2016), and Michoud et al. study connected components when filtering ghost objects in multi-object reconstruction (Michoud et al. 2008). The example above addresses the specific six-letter question. No general novelty claim is made for visual-hull theory.

# AI Usage

OpenAI Dot identified the source question, constructed and checked the four-dimensional cell set, and wrote the component criterion and common-cross construction. The certificate uses exact finite tuple membership and adjacency.

# AI Reviewers

An independent OpenAI reviewer checked the 1998 primary formulation, the connected-interior criterion and the exact six shadow masks, and independently reproduced the counts of allowed and connected cells.





Agarwal, Pankaj K., and Joseph O’Rourke. 1998. “Computational Geometry Column 34.” *International Journal of Computational Geometry and Applications* 8 (5–6): 637–42. <https://doi.org/10.1142/S021819599800031X>.





Laurentini, Aldo. 1994. “The Visual Hull Concept for Silhouette-Based Image Understanding.” *IEEE Transactions on Pattern Analysis and Machine Intelligence* 16 (2): 150–62. <https://doi.org/10.1109/34.273735>.





Michoud, Brice, Saïda Bouakaz, Erwan Guillou, and Hector Briceño. 2008. “Largest Silhouette-Equivalent Volume for 3D Shapes Modeling Without Ghost Object.” INRIA-00326774. <https://hal.science/inria-00326774>.





Trager, Matthew, Martial Hebert, and Jean Ponce. 2016. “Consistency of Silhouettes and Their Duals.” In *Proceedings of the IEEE Conference on Computer Vision and Pattern Recognition*. <https://openaccess.thecvf.com/content_cvpr_2016/papers/Trager_Consistency_of_Silhouettes_CVPR_2016_paper.pdf>.




