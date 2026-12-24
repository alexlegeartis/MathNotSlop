# The conjecture

In [@hull15 Section 3.1, after Theorem 3.5], Hull conjectures that every locally valid MV-assignment of $S(m,n)$ admits a global flat fold. Here $S(m,n)$ is an $m\times n$ grid of square twists with aligned pleats and mirror-image twists as needed; Figure 2 of that paper depicts an alternating $2\times2$ grid. There is no numerical restriction on the pleat widths or spacing in the statement. Hull's theorem counts locally valid assignments; we concern ourselves only with the subsequent global conjecture. The recent work of Hull, Michelen and Yap [@hmy25 Section 3.1] describes the local flip graph of the twist tessellation; its global obstruction theorem concerns a different crease pattern, namely the square grid of stamps.

::: theorem
There is an alternating-chirality square-twist tessellation $S(2,2)$ all of whose vertices are locally flat-foldable with their assigned mountain-valley labels but which admits no noncrossing global flat fold.
:::

The construction uses relatively wide twists, rather than specifying the scale in the illustrative drawing of [@hull15]. Our conclusion concerns the general geometrical class in the conjecture, not a possible restricted class with a fixed width-to-spacing ratio.

# The crease pattern

The paper is $[0,20]^2$. Divide it notionally into four $10\times10$ patches, whose centers are $(5,5),(15,5),(5,15),(15,15)$. In each patch draw the diamond with vertices $c+4e_1,c+4e_2,c-4e_1,c-4e_2$, where $c$ is its center. From each diamond vertex draw the outward radial segment and a perpendicular tangent segment extending to the patch boundary. In the patches with centers $(5,5)$ and $(15,15)$ use the tangent direction obtained by rotating the outward radial direction counterclockwise by $90^\circ$; in the other two patches rotate clockwise. These segments align across each common patch boundary, yielding continuous pleats; the patch boundaries themselves are not creases. The gap between adjacent diamonds is $2$. All faces are convex polygons.

Assign M to every diamond edge and radial segment and V to every tangent segment, with the same labels on their aligned continuations. At each diamond vertex the sector angles are $45^\circ,90^\circ,135^\circ,90^\circ$ in cyclic order or its reverse. The unique smallest sector of $45^\circ$ is bounded by an M crease and a V crease, so it can be crimped. The two remaining creases are both M, and the two remaining sector angles are $135^\circ$. This is exactly the local flat-foldability criterion for this square-twist assignment. The boundary endpoints cause no local constraints.

# The unavoidable layer-order contradiction

Across each crease a prospective flat fold maps adjacent faces by a relative planar reflection. In a noncrossing flat fold of convex faces, two faces with overlapping interiors have a single relative layer order on their interior overlap. Write $X>Y$ if $X$ is above $Y$ there. Suppose an image of a crease shared by $U,V$ meets the interior of a third face $T$ at a relative-interior point of the crease. Then $T$ cannot be between $U$ and $V$: in a neighborhood of that point it crosses the crease image, whereas $U$ and $V$ lie together on its folded side. Otherwise the fold would pass through $T$. This is the standard taco-tortilla constraint for noncrossing layer orders [@akitaya24 Section 3.2]. We will use no condition beyond these necessary ones and the prescribed M/V signs.

Take $A,C$ to be the lower-left and lower-right diamonds. Between them are pleat faces $B,D$ and the rectangular face $R$, in the adjacency chain $A,B,R,D,C$. Table 1 specifies their unfolded polygons in cyclic vertex order. Fix the prospective folded image of $A$ pointwise. The same table gives all five forced folded images, from the successive reflections in the original crease lines $x+y=14$, $x=9$, $x=11$, and $y=x-6$.

   Face  Original vertices                 Folded vertices
  ------ --------------------------------- -----------------------------
   $A$   $(9,5),(5,9),(1,5),(5,1)$         same
   $B$   $(5,9),(9,5),(9,15),(5,11)$       $(5,9),(9,5),(-1,5),(3,9)$
   $R$   $(9,5),(11,5),(11,15),(9,15)$     $(9,5),(9,7),(-1,7),(-1,5)$
   $D$   $(11,5),(15,9),(15,11),(11,15)$   $(9,7),(5,3),(3,3),(-1,7)$
   $C$   $(19,5),(15,9),(11,5),(15,1)$     $(1,7),(5,3),(9,7),(5,11)$

  : Five original faces and their prospective planar images.

For direct verification, the five maps are $$(x,y),\quad (14-y,14-x),\quad (14-y,x-4),\quad
(14-y,18-x),\quad (20-x,12-y),$$ respectively. The first and last preserve orientation, the second and fourth reverse orientation. The creases $AB$ and $CD$ are both mountain folds, so the relative order of the reversed-orientation pleats against the preserved-orientation diamonds has the same sign: $$B>A\quad\Longleftrightarrow\quad D>C. \tag{1}$$ The folded crease segments $AB,BR,RD,CD$ are respectively $$\begin{split}
&(5,9)\text{--}(9,5),\qquad (-1,5)\text{--}(9,5),\\
&(-1,7)\text{--}(9,7),\qquad (5,3)\text{--}(9,7).
\end{split}$$ The following strict incidences are read directly from Table 1:

::: center
   Crease   Relative-interior point   Strictly containing third face
  -------- ------------------------- --------------------------------
    $BR$            $(5,5)$                        $A$
    $AB$            $(8,6)$                        $R$
    $RD$            $(4,7)$                        $B$
    $BR$            $(4,5)$                        $D$
    $CD$            $(8,6)$                        $R$
    $RD$            $(5,7)$                        $C$
:::

At each such point both adjacent folded faces overlap the interior of the third face on one side of the crease.

If $B>A$, the first constraint gives $R>A$, the second gives $R>B$, the third gives $D>B$, the fourth gives $D>R$, the fifth gives $C>R$, and the sixth gives $C>D$. If $B<A$, precisely the same reasoning with every comparison reversed gives $C<D$. Therefore $$B>A\quad\Longleftrightarrow\quad C>D. \tag{2}$$ The two equivalences (1) and (2) contradict each other. No extension of the five-face order to the other faces is possible.

This proves the claimed local-but-not-global assignment using only exact polygon geometry. In particular the obstruction does not rely on a choice of continuous rigid folding motion. $\square$

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot identified the conjecture, constructed the dense square-twist grid, and developed the exact layer-order contradiction.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI reviewer verified the primary statement, crease alignment and local foldability, the reflection maps, all six strict incidences by exact integer cross-products, and the facewise noncrossing constraint.
