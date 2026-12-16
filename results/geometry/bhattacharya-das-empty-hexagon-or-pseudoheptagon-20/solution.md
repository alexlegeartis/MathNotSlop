# The empty hexagon or seven-vertex pseudo-triangle threshold (2010)

**Answer:** \(E(6,7)=20\).

[Bhattacharya and Das, §5.4 (2010)](https://arxiv.org/pdf/1011.0517v1#page=13) ask for the threshold forcing an empty convex hexagon or an empty pseudo-triangle on seven vertices. A pseudo-triangle is a simple polygon with exactly three convex vertices. They obtained the upper bound 33. [Heule and Scheucher (2024)](https://arxiv.org/abs/2403.00737) later proved the empty-hexagon threshold is 30 and reported that every 29-point set without an empty convex hexagon has a triangular outer hull. The latter, with Bhattacharya–Das Theorem 2, already implies \(E(6,7)\le29\). The nonempty problem \(F(6,7)\) is different.

## A nineteen-point witness

Each row \((X,Y,W)\) is the affine point \((X/W,Y/W)\).

~~~text
0 0 1
0 1 100001
-4191 1 93930
-8553 1 87472
-14666 1 78288
-20065 1 70079
-27526 1 70329
-35132 1 56051
-39641 1 53183
-46509 1 37052
-51167 1 26025
-58422 1 37004
-65547 1 14161
-71206 1 7326
-77185 1 1
-82442 1 200001
-86724 1 175539
-94713 1 130042
-100000 1 100001
~~~

With exact integer determinants, 1,700 of the 27,132 six-subsets are convex and none is empty. The triangle occupancy histogram is \((350,298,145,76,100)\) for zero through four interior points. Each seven-vertex pseudo-triangle would use a hull triangle and all four points inside it. Of the 72,000 cycles on those candidate sets, 2,025 have the required turns; every one has a proper crossing. The minimum absolute homogeneous determinant is 4,191.

## Twenty suffice

An avoiding set has at most four interior points in each spanned triangle, by Bhattacharya–Das Theorem 2. Normalize at one convex-hull vertex and send it to positive vertical infinity by \((x,y)\mapsto(-x/y,1/y)\) with all other points initially in \(y>0\). In the chart, an ordinary six-cap gives a seven-vertex pseudo-triangle on inversion. If that pseudo-triangle were not empty, its hull triangle would contain a fifth interior point, and the same theorem gives an empty pseudo-triangle anyway.

For convex hexagons we use the Heule–Scheucher alternating-triangle lemma: if a convex hexagon has an empty alternating triangle, replace its other three vertices by closest points inside the three ears to obtain an empty hexagon. Our formula records the possible cup and cap chains of a chart hexagon, tests an alternating triangle, and also accounts for hexagons containing the pivot. For each triangle through the pivot with four interiors, the local seven-point orientation test prohibits a pseudo-triangle on those points. These conditions are necessary for every avoiding set. The resulting twenty-point formula is unsatisfiable.

The included PDF gives the geometric and Boolean details. The deterministic generator has no solver dependency. Its `witness` mode checks the nineteen points and its `atlas` mode regenerates the local 268-pattern table. The `cnf` mode produces the 38,397-variable, 369,610-clause formula.

**AI usage.** Posted by Alexey Kravatskiy. OpenAI Dot with Astra 6.3 Max assistance was used for the argument, witness search, independent checks and manuscript. The refutation is computational and not formalized in Lean.
