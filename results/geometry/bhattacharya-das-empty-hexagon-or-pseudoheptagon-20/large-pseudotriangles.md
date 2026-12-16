# The large pseudo-triangle range of the empty-hexagon threshold (2010)

**Result.** \(E(6,\ell)=30\) for every \(\ell\ge13\), where \(E(6,\ell)\) forces an empty convex hexagon or an empty pseudo-triangle with \(\ell\) vertices. This is the exact large-\(\ell\) range of the question studied by [Bhattacharya and Das (2010), §§5.4 and 7](https://arxiv.org/abs/1011.0517v1). We do not claim equality at \(\ell=12\) or below.

Thirty points force an empty convex hexagon by [Heule and Scheucher (2024)](https://arxiv.org/abs/2403.00737). For the reverse inequality, use [Overmars's 29-point configuration](https://eurogiga.sai.tugraz.at/posezo/n29_c1_no_convex_6_hole/n29_c1_no_convex_6_hole.php), which has no empty convex hexagon. Its largest empty pseudo-triangles have exactly 12 vertices.

For a fixed triangle of corners, each concave side chain of an empty pseudo-triangle cuts off a convex pocket. Enumerate the three pocket lists in polar order around the side endpoints. Mask each by the input points it covers; after choosing two pockets, the complement forces the third. The cyclic turn and edge-crossing tests are exact. Since every empty pseudo-triangle has three such pockets, the enumeration is exhaustive. Run `python3 verify.py` for the coordinates, the independent empty-hexagon count, and the integer verification.

**AI usage.** Posted by Alexey Kravatskiy. OpenAI Dot and Astra 6.3 Max assisted with the finite enumeration, checks and manuscript. The computation is not formalized in Lean.

