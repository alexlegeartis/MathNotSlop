# A locally flat-foldable square-twist grid with no global flat fold (2015)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 24 December 2026; revised 31 December 2026

## Abstract
We prove that an alternating $2\times2$ square-twist tessellation has a locally flat-foldable mountain–valley assignment with no globally consistent flat fold, refuting Thomas C. Hull's conjecture (2015) without a prescribed spacing. The faces are explicit integral quadrilaterals; local rigid folds satisfy the nonpenetration conditions, whereas six strict crease–face incidences force incompatible global layer comparisons. A different assignment shows that the underlying crease pattern itself admits a flat-folded state.

A flat fold maps each face of a planar crease pattern isometrically into the plane, with compatible images along creases and no crossing of paper layers. An MV-assignment specifies a mountain (M) or valley (V) fold on every crease. Hull ([Hull (2015)](https://doi.org/10.1090/mbk/095.1/01); Section 3.1, Theorem 3.5) counts the locally valid MV-assignments of square-twist tessellations $S(m,n)$: the square twists are arranged in a rectangular grid, with aligned pleats and mirror-image twists as necessary. He asks whether these local assignments suffice globally.

> We conjecture that all of these MV-assignments of $S(m,n)$ are globally flat-foldable as well.
> Thomas C. Hull, [after Theorem 3.5, p. 4](https://arxiv.org/pdf/1601.02727v1#page=4) (2015) ([Hull (2015)](https://doi.org/10.1090/mbk/095.1/01)).

The conjecture specifies no numerical ratio between square size and pleat spacing. We use a dense grid, and do not claim failure for a separately prescribed wide spacing. Our conclusion concerns static flat-foldability, not the existence of a continuous folding motion.

**Theorem 1.** There is a flat-foldable alternating square-twist crease pattern $S(2,2)$ with an MV-assignment for which every vertex has a valid local flat fold but no global flat-folded state realizes that assignment.

*Proof.*
The construction makes two neighboring twists interact through a single rectangular face. Their creases intersect other folded faces in such a way that local nonpenetration transfers a layer comparison around a circuit, reversing its required value.

### The crease pattern.
The sheet is $[0,20]^2$. Divide it notionally into four $10\times10$ patches with centers $(5,5),(15,5),(5,15),(15,15)$. In each patch draw the diamond with vertices $c\pm4e_i$, $i=1,2$, where $c$ is its center and $e_1,e_2$ are the coordinate unit vectors. From each diamond vertex draw the outward radial segment and a perpendicular tangent segment, both ending at the patch boundary. The tangent direction is obtained from the outward radial direction by a counterclockwise quarter-turn at the lower-left and upper-right twists, and a clockwise quarter-turn at the other two. Thus the pleats align at patch boundaries. Those boundaries are not themselves creases. The gap between adjacent diamonds is $2$.

Assign M to every diamond edge and radial segment and V to every tangent segment. At a shared patch boundary there are two pairs of aligned segments, one pair of each label; merge each pair into one straight crease. The result has 40 actual creases and 16 interior vertices. The only other crease endpoints are the 16 points where a crease meets the paper boundary. In each patch the diamond sides and radial and tangent segments have no intersections except their designated endpoints; across a patch boundary only the aligned segments meet. No artificial patch seam has been added.

For clarity, the complete list of faces can be generated from the nine representatives below by reflection in $x=10$, $y=10$, and both, retaining distinct polygons. Vertices are written counterclockwise. The columns $m$ and $a$ give the number of copies and the area of each.

|  | Vertices | $m$ | $a$ |
| --- | --- | --- | --- |
| 1 | $(0,5),(0,0),(1,0),(1,5)$ | 4 | 5 |
| 2 | $(0,9),(0,5),(1,5),(5,9)$ | 4 | 12 |
| 3 | $(0,11),(0,9),(5,9),(5,11)$ | 2 | 10 |
| 4 | $(1,5),(1,0),(5,0),(5,1)$ | 4 | 12 |
| 5 | $(1,5),(5,1),(9,5),(5,9)$ | 4 | 32 |
| 6 | $(5,1),(5,0),(15,0),(15,1)$ | 2 | 10 |
| 7 | $(9,5),(5,1),(15,1),(11,5)$ | 2 | 24 |
| 8 | $(5,11),(5,9),(9,5),(9,15)$ | 2 | 24 |
| 9 | $(9,15),(9,5),(11,5),(11,15)$ | 1 | 20 |

All these polygons are strictly convex and contained in the sheet. For any two distinct polygons one edge of one separates their interiors, as can be checked by the signs of the cross products with its directed edge vector. The sides, counting each shared side once, are exactly the 40 creases and the 20 segments of the paper boundary. The areas total 400, so the closed polygons cover the sheet: any point outside their closed union would have a relative neighborhood of positive area. Their open interiors are exactly the 25 faces.

### Local flat folds.
At each interior vertex the four sector angles are $45^\circ,90^\circ,135^\circ,90^\circ$ or the reverse. We exhibit actual local folded states, rather than only check their angle and label counts. Center coordinates at the vertex and choose an orthogonal frame in which the outward radial and tangent directions are east and north. The four crease rays in cyclic order are N, NW, SW, E, with labels V, M, M, M. Number the sectors $0,1,2,3$ between consecutive rays. In this frame their folded maps are
$$
\begin{array}{c|cccc}
 i&0&1&2&3\\\hline
 (x,y)\mapsto&(y,-x)&(-x,y)&(-y,x)&(y,x).
\end{array}
$$
These are rigid maps and adjacent maps agree along their shared ray. The folded rays, in the same cyclic enumeration of the original rays, are E, NE, SE, N. The sector images have interiors
$$
\begin{array}{c|l}
0&0<y<x\\
1&-x<y<x\\
2&x>0,\ -x<y\\
3&x>0,\ y>0.
\end{array}
$$
Take the layer order $2,3,0,1$ from top to bottom. In the convention that a mountain places the positively oriented face above the negatively oriented one, the four comparisons give the prescribed V, M, M, M labels. The images of the E and NE rays lie, respectively, in the interiors of sectors $1,2$ and $2,3$. In the first case the two sectors sharing the ray are $3,0$; in the second they are $0,1$. In neither case is a third sector between the two sectors sharing the folded ray. The other two folded rays do not pass through a third sector's interior. Distinct rays have no common segment of positive length. These are precisely the relevant nonpenetration conditions at the vertex (see Akitaya, Demaine and Ku ([Akitaya–Demaine–Ku (2026)](https://doi.org/10.1007/978-981-96-6561-7_14); Sections 3.1–3.3), using the [author preprint](https://erikdemaine.org/papers/FlatFolder_OSME2024/paper.pdf) numbering).

If the original frame reverses orientation, reverse the displayed layer order; this compensates for the determinant changes and preserves all conditions and labels. Restrict the maps to a sufficiently small neighborhood of the vertex, with no nonincident crease. This gives a local flat-folded state on the actual sheet. At a boundary crease endpoint the single crease can be folded locally without other constraints.

### A global obstruction.
For a putative flat fold, write $X>Y$ if $X$ is above $Y$ on their interior overlap. This comparison need not be defined for nonoverlapping faces. It is constant on the interior overlap of two convex folded faces: the overlap is convex, and consistency of the layer order along the straight segment between any two common interior points forces the same comparison. If a folded crease shared by $U,V$ meets the interior of a third face $T$ at a relative-interior point of the crease, then $T$ cannot lie between $U,V$ where all three overlap near the crease. Indeed $U,V$ occupy the same folded side of the crease; a layer between them that crosses this crease would penetrate the paper. This is the taco–tortilla condition of ([Akitaya–Demaine–Ku (2026)](https://doi.org/10.1007/978-981-96-6561-7_14); Section 3.1(4b) and Section 3.2). Thus, whenever the indicated interior overlaps are present,
$$
 U>T\quad\Longleftrightarrow\quad V>T.\tag{1}
$$
No transitive global ordering of all the faces is assumed in this argument.

Let $A,C$ be the lower-left and lower-right diamond faces. Between them there are two pleat faces $B,D$ and one rectangular face $R$, with the adjacency chain $A,B,R,D,C$. The unfolded quadrilaterals, in cyclic vertex order, are

| Face | Vertices |
| --- | --- |
| $A$ | $(9,5),(5,9),(1,5),(5,1)$ |
| $B$ | $(5,9),(9,5),(9,15),(5,11)$ |
| $R$ | $(9,5),(11,5),(11,15),(9,15)$ |
| $D$ | $(11,5),(15,9),(15,11),(11,15)$ |
| $C$ | $(19,5),(15,9),(11,5),(15,1)$. |

Normalize the planar image of $A$ to the identity, using the inverse of its rigid map. On either side of a fully folded crease the maps agree at two distinct points and have opposite orientation. Hence the relative map is reflection in the crease line: these requirements uniquely determine a planar rigid map. In order along the above chain the original crease lines are $x+y=14$, $x=9$, $x=11$, $y=x-6$. The forced maps of the five faces are
$$
\begin{array}{c|l}
 A&(x,y)\\
 B&(14-y,14-x)\\
 R&(14-y,x-4)\\
 D&(14-y,18-x)\\
 C&(20-x,12-y).
\end{array}
$$
In particular $A,C$ preserve orientation and $B,D$ reverse it. The two diamond creases $AB,CD$ are mountains. Thus their prescribed labels imply
$$
 B>A\quad\Longleftrightarrow\quad D>C.\tag{2}
$$
This equivalence is unaffected by any common reflection used in the initial normalization. The folded vertices are

| Face | Folded vertices |
| --- | --- |
| $A$ | $(9,5),(5,9),(1,5),(5,1)$ |
| $B$ | $(5,9),(9,5),(-1,5),(3,9)$ |
| $R$ | $(9,5),(9,7),(-1,7),(-1,5)$ |
| $D$ | $(9,7),(5,3),(3,3),(-1,7)$ |
| $C$ | $(1,7),(5,3),(9,7),(5,11)$. |

The four relevant folded creases are consequently
$$
\begin{array}{c|l}
 AB&(5,9)\text{--}(9,5)\\
 BR&(-1,5)\text{--}(9,5)\\
 RD&(-1,7)\text{--}(9,7)\\
 CD&(5,3)\text{--}(9,7).
\end{array}
$$
The following six rows give a point $p$ in the relative interior of the folded crease and strictly inside the third face $T$, and a nearby point $q$ lying in all three open folded faces. The quantities $b_p,b_q$ are the least oriented side cross products at $p$ in $T$, and at $q$ in the three faces, respectively, with the polygon orientations chosen counterclockwise. They certify strictness directly by the vertex table.

| Crease | $T$ | $p$ | $q$ | $b_p$ | $b_q$ |
| --- | --- | --- | --- | --- | --- |
| $BR$ | $A$ | $(5,5)$ | $(5,51/10)$ | 16 | 1 |
| $AB$ | $R$ | $(8,6)$ | $(8,59/10)$ | 2 | $2/5$ |
| $RD$ | $B$ | $(4,7)$ | $(4,69/10)$ | 4 | 1 |
| $BR$ | $D$ | $(4,5)$ | $(4,51/10)$ | 4 | 1 |
| $CD$ | $R$ | $(8,6)$ | $(8,61/10)$ | 2 | $2/5$ |
| $RD$ | $C$ | $(5,7)$ | $(5,69/10)$ | 16 | 1 |

By convex interpolation from $q$ toward $p$ there are triple-interior points arbitrarily close to $p$, so (1) applies at each of these strict incidences. In the order of the rows, it yields
$$
\begin{aligned}
 B>A&\Longleftrightarrow R>A
 \Longleftrightarrow R>B
 \Longleftrightarrow D>B\\
 &\Longleftrightarrow D>R
 \Longleftrightarrow C>R
 \Longleftrightarrow C>D.
\end{aligned}
$$
Here antisymmetry converts a comparison with the third face into its reversed comparison whenever needed. The last comparison contradicts (2): on the overlap of $C$ and $D$ exactly one of $C>D$ and $D>C$ holds. Thus no global flat fold realizes the prescribed MV-assignment.

### Admissibility of the underlying grid.
Hull's initial definition concerns crease patterns that admit a flat fold with some labels. We supply a separate folding certificate for our underlying pattern, since the preceding obstruction concerns only its chosen labels. Number the 25 faces $0,\ldots,24$ by sorting each set of four vertices lexicographically and then sorting the resulting lists. Start with the identity map on face $0$. Propagate maps across shared sides by composing with reflection in the original crease line, making every crease fully folded. The following maps certify consistency: for each shared side the two maps agree at its endpoints and have opposite determinants. In particular these maps arise by the indicated propagation.

| Face | Map | Face | Map |
| --- | --- | --- | --- |
| 0 | $(x,y)$ | 13 | $(x-8,22-y)$ |
| 1 | $(x,10-y)$ | 14 | $(x-8,y-8)$ |
| 2 | $(x,y-8)$ | 15 | $(14-x,y-8)$ |
| 3 | $(x,14-y)$ | 16 | $(8-y,x-14)$ |
| 4 | $(x,y-16)$ | 17 | $(y-12,18-x)$ |
| 5 | $(2-x,y)$ | 18 | $(22-x,y)$ |
| 6 | $(y-4,6-x)$ | 19 | $(x-16,y-8)$ |
| 7 | $(2-x,y-16)$ | 20 | $(x-16,10-y)$ |
| 8 | $(16-y,x-2)$ | 21 | $(x-16,14-y)$ |
| 9 | $(x-8,y)$ | 22 | $(22-x,y-16)$ |
| 10 | $(x-8,2-y)$ | 23 | $(x-16,y)$ |
| 11 | $(10-x,y-8)$ | 24 | $(x-16,y-16)$ |
| 12 | $(x-8,y-16)$ |  |  |

A layer order for the resulting polygon images, from top to bottom, is
$$\tag{3}
\begin{aligned}
23,18,9,10,4,7,16,20,12,19,13,21,17,15,\qquad\\
22,14,24,11,8,3,2,1,6,5,0.
\end{aligned}
$$
For each crease, choose its mountain or valley label from the comparison in (3) and the orientation of its adjacent maps. We verify the nonpenetration conditions with finite exact arithmetic.

Write $[a,b,x]=\det(b-a,x-a)$ for a directed side $a,b$ and any point $x$. To reproduce these checks, orient every image polygon counterclockwise. Two images overlap in positive area exactly when, for every edge of either polygon, some vertex of the other gives strictly positive cross product. This is the separating-axis criterion for convex polygons. It gives 248 overlapping face pairs. For face $T$ and each folded crease $a,b$ not bordering $T$, intersect $(0,1)$ with the four strict linear inequalities
$$
 [c,d,a]+t([c,d,b]-[c,d,a])>0,
$$
where $c,d$ run over the directed edges of $T$. Exactly 340 tests give nonempty intervals. In every one the two faces adjacent to the crease have the same ordering relative to $T$ in (3). Finally, test each pair of distinct folded creases for collinearity and positive-length overlap of their coordinate intervals, retaining pairs with four distinct, mutually overlapping adjacent faces. There are eight such pairs, with adjacent face quadruples
$$
\begin{array}{rrrr}
1,2,19,20&2,3,19,21&0,5,4,7&5,6,15,17\\
7,8,15,16&6,11,17,22&8,11,16,18&18,23,22,24.
\end{array}
$$
For each quadruple $(i,j,k,l)$ the sum of the four signs of the comparisons $i$ with $k,l$ and $j$ with $k,l$ is divisible by four. Thus no two pleats interleave in the taco–taco constraints. Creases incident to a common face cannot have a positive-length overlap in its image, since its distinct sides are carried by a rigid map. Order (3) automatically satisfies antisymmetry and transitivity, and there are no unfolded creases. These checks are the facewise conditions of ([Akitaya–Demaine–Ku (2026)](https://doi.org/10.1007/978-981-96-6561-7_14); Section 3.2), which are equivalent to a flat-folded state by its Theorem 1. Therefore this different assignment is a valid flat fold of the same underlying grid. Together with the local construction and the global contradiction this proves the theorem.
□

## Related work
Hull, Michelen and Yap ([Hull–Michelen–Yap (2025)](https://arxiv.org/abs/2502.04279v1); Section 3.1, Proposition 16) show that the local flip graph for square-twist tessellations is a hypercube. Their Theorem 2 addresses global obstructions for random assignments of the ordinary square grid of stamps, a different pattern. Matsukawa, Yamamoto and Mitani ([Matsukawa–Yamamoto–Mitani (2017)](https://www.heldermann-verlag.de/jgg/jgg21/j21h2mats.pdf); pp. 175–177) exhibit global layer-order obstructions and enumerate flat-foldable square/diagonal-grid patterns; their examples do not establish this square-twist-grid obstruction. Here the geometry is fixed explicitly, and all comparisons in the contradiction are forced on strict overlaps of five actual faces.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/d1ae788f951654c1a67cd41154626da9e8cf627a/results/discrete-geometry-and-point-configurations/hull-square-twist-global-obstruction/lean) verifies the actual labeled crease geometry, the 25 convex faces forming the sheet, the absence of spurious intersections, the explicit local rigid maps and all their layer conditions. It also proves nonexistence of both facewise and pointwise global flat-folded states of the specified assignment, without additional mathematical hypotheses. The pointwise proof derives the overlap comparisons by straight interpolation and applies local nonpenetration at each strict crease incidence. This is a verification of the explicit geometric models, not a formalization of every general equivalence of origami models. The separate admissibility certificate (3) is checked by exact finite arithmetic, not by the Lean theorem.

## AI Usage
OpenAI Dot identified the conjecture, constructed the dense square-twist grid and the layer-order obstruction, and developed the expanded geometric proof and its Lean formalization.

## AI Reviewers
Independent OpenAI reviewers checked the source question, the local and global folding argument and the formalization; all of its modules were independently replayed. The separate admissibility certificate was checked independently by exact polygon and layer-order arithmetic, not by Lean. No human expert review is claimed.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/discrete-geometry-and-point-configurations/hull-square-twist-global-obstruction/note.pdf) used the local angle-crimp criterion and the five-face layer contradiction. This revision supplies the full geometric partition, explicit local folded maps, strict triple-overlap certificates and a pointwise proof of the comparison constraints, together with a separate admissibility check for the underlying pattern. The spacing limitation is unchanged.

## References

- Hugo A. Akitaya, Erik D. Demaine, and Jason S. Ku. *Computing Flat-Folded States*. In Guoxing Lu, Zhong You, and Michael Assis (eds.), Origami8, Volume III, Lecture Notes in Mechanical Engineering, pp. 201–219, Springer, 2026. [DOI](https://doi.org/10.1007/978-981-96-6561-7_14).
- Thomas C. Hull. *Coloring connections with counting mountain-valley assignments*. Origami6: Proceedings of the Sixth International Meeting on Origami in Science, Mathematics, and Education, pp. 3–10, American Mathematical Society, 2015. [DOI](https://doi.org/10.1090/mbk/095.1/01) · [arXiv:1601.02727v1](https://arxiv.org/abs/1601.02727v1).
- Thomas C. Hull, Marcus Michelen, and Corrine Yap. *On random locally flat-foldable origami*, 2025. [arXiv:2502.04279v1](https://arxiv.org/abs/2502.04279v1).
- Yoshihisa Matsukawa, Yohei Yamamoto, and Jun Mitani. *[Enumeration of Flat-Foldable Crease Patterns in the Square/Diagonal Grid and Their Folded Shapes](https://www.heldermann-verlag.de/jgg/jgg21/j21h2mats.pdf)*. Journal for Geometry and Graphics, 21(2):169–178, 2017.
