# A nonseparated perfect dissection into 30 equilateral triangles (2010)

Alexey Kravatskiy · 29 December 2026

## Historical source

Aleš Drápal and Carlo Hämäläinen, *An enumeration of equilateral triangle dissections*, Discrete Applied Mathematics 158(14) (2010), 1479–1495, DOI [10.1016/j.dam.2010.04.012](https://doi.org/10.1016/j.dam.2010.04.012). The [April 2010 arXiv v2](https://arxiv.org/pdf/0910.5199v2#page=11), §3.2, p.11, explicitly asks whether there is a nonseparated perfect dissection. This is absent from the October 2009 v1 §3.2; cite 2010 as the explicitly checked question date. Both the arXiv v2 text and the publisher's indexed full text give the same explicit question and definitions. The authors enumerate perfect dissections through size 20 and observe no nonseparated example in that range.

Their definition in the introduction, p.3: triangles of equal side length but opposite up/down orientations count as different, so perfect means no repeated oriented sizes. A dissecting line is a line containing some tile side, parallel to one of the outer sides. The dissection is separated if the union of tile sides along each such line is one contiguous segment and no vertex is incident to six triangles. The problem does not require the stronger six-triangle condition specifically: disconnected tile-edge union along a single dissecting line suffices. We give an explicit positive answer with 30 pieces.

## Construction and exact certificate

Use oblique coordinates (x,y) in the plane, mapped to Euclidean coordinates (x+y/2, sqrt(3)y/2). For integers or rationals x,y and s>0, define the upright triangle U(x,y,s) by the vertices (x,y),(x+s,y),(x,y+s); define the downward triangle D(x,y,s) by (x+s,y),(x,y+s),(x+s,y+s). All have Euclidean side length s. The outer triangle of side L is U(0,0,L).

We use two known perfect dissections from the original paper. Their diagrams are Figure 8 left (arXiv v2 p13, side 39), and Figure 9 right (arXiv v2 p14, side 48). The following exact integer coordinates represent those diagrams; the tables and the certificate below establish the geometry independently of graphical precision. Each tuple is (x,y,s,orientation), with + and − meaning U and D respectively.

A, side 39, 15 tiles:
| x | y | s | orientation |
|---:|---:|---:|:---:|
|10|20|2|+|
|5|20|7|−|
|0|19|8|+|
|0|22|5|−|
|5|19|3|−|
|0|11|8|−|
|0|0|19|+|
|8|20|2|−|
|8|11|11|+|
|10|11|9|−|
|0|27|12|+|
|12|20|7|+|
|5|22|5|+|
|19|0|20|+|
|8|0|11|−|

B, side 48, 16 tiles:
| x | y | s | orientation |
|---:|---:|---:|:---:|
|7|25|5|+|
|12|20|8|−|
|0|39|9|+|
|9|25|3|−|
|20|0|28|+|
|12|20|8|+|
|0|30|9|−|
|9|28|11|+|
|7|20|5|−|
|0|0|20|+|
|0|20|12|+|
|0|32|7|+|
|0|0|20|−|
|7|30|2|+|
|0|25|7|−|
|7|28|2|−|

Exact verification of both input dissections: for a tuple with parameters (x,y,s), its ranges of x and y are [x,x+s] and [y,y+s]. Its range of x+y is [x+y,x+y+s] for U, or [x+y+s,x+y+2s] for D. All three ranges obey x>=0, y>=0 and maximum x+y<=L in the appropriate table. For every unordered pair of triangles, at least one of the three coordinate ranges has disjoint interiors. To make the finite arithmetic check reproducible, test the x-ranges first, then y-ranges and then x+y-ranges, counting a pair only under its first successful test. The counts computed exactly from the tables are:

| table | x | y | x+y | no separating range | sum s² |
|---|---:|---:|---:|---:|---:|
| A | 50 | 38 | 17 | 0 | 1521 |
| B | 55 | 49 | 16 | 0 | 2304 |

The pair counts add to 105=binom(15,2) and 120=binom(16,2); a coordinate-range separation is sufficient for disjoint triangle interiors. The Euclidean area of a tile is sqrt(3)s²/4. Since 1521=39² and 2304=48², and all closed tiles are contained inside their respective outer triangles, their union has the full area of the outer triangle. Any point omitted by the finite closed union would have a relative neighborhood of positive area in the outer triangle, a contradiction. Thus both are exact dissections. Each table visibly contains no duplicate pair (s,orientation), so both are perfect.

Remove A's tile D(5,19,3), with vertices (5,22),(8,22),(8,19). Insert the image of all 16 tiles of B under

    T(u,v) = (5+(u+v)/16, 22−v/16).

In Euclidean coordinates this is a reflection across a horizontal axis followed by scaling by 1/16 and translation. It maps the outer vertices (0,0),(48,0),(0,48) of B onto precisely the three vertices of the removed tile, so the inserted tiles fill it disjointly and reverse orientation. This replacement yields 15−1+16=30 tiles. All 14 surviving A tiles have side at least 2, whereas the largest inserted side is 28/16=7/4<2. Thus no inserted size can coincide with a surviving size. The uniform similarity reverses every orientation, preserving inequality of the oriented sizes within B. Hence the entire new dissection is perfect. Multiplying all coordinates by 16 makes every side and vertex coordinate integral, giving outer side 624, if integer sides are required.

For nonseparation, examine the horizontal line y=20. In the surviving A tiles, the only horizontal sides on this line are [10,12], [10,19], and [12,19] in the x-coordinate, as is directly checked from the A table (for U use y, for D use y+s). Their union is [10,19].

The line y=20 corresponds under T to v=32. In B, the only horizontal sides along v=32 are both [0,7] in the u-coordinate: they come from U(0,32,7) and D(0,25,7). Their images under T have x-coordinate interval [7,119/16]. Consequently the union of every tile side contained in the line y=20 in the final dissection is exactly

    [7,119/16] ∪ [10,19].

These are two nonempty separated components because 119/16<10. The original definition therefore implies nonseparation. The 30-piece construction answers the entire existence question. No minimum size between 21 and 30 is asserted, nor a six-valence example.

## Related work and scope

The construction combines the two published seed dissections. The new witness is the choice of placement, oriented-size separation and disconnected-line certificate. A compound dissection need not be nonseparated: see Stuart Anderson's [An introduction to triangled equilateral triangles](https://www.squaring.net/tri/tet/tet.html) for historical compound terminology. Hämäläinen's [A few dissections of order 18](https://carlo-hamalainen.net/2012/03/17/a-few-dissections-of-order-18/) (2012) describes a correction to an enumeration, not the exact existence statement. Richter, *Tilings of convex polygons by equilateral triangles of many different sizes*, Discrete Mathematics 343 (2020), 111745 ([10.1016/j.disc.2019.111745](https://doi.org/10.1016/j.disc.2019.111745), [arXiv:1903.10431](https://arxiv.org/abs/1903.10431)), addresses tile-size bounds under translational perfection. No exact prior example was located in the literature examined; the priority search is not exhaustive. We do not assert minimum size or a six-tile vertex.

## AI Usage

OpenAI Dot developed the argument and prepared the note.

## AI Reviewers

A separate OpenAI Dot agent independently checked the proof, coordinate certificate, original statement and related literature. No human or Lean verification is claimed.
