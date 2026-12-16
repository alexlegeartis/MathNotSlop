# Empty convex hexagons in 3-convex point sets (2010)

**Result: \(N(3,6)=19\).** A point set is 3-convex if every triangle spanned by three of its points contains at most three points in its interior. \(N(3,6)\), in the notation of [Bhattacharya–Das, §5.4 (2010)](https://arxiv.org/pdf/1011.0517v1#page=13), is the least size forcing an empty convex hexagon in a 3-convex set in general position. [Valtr's 2002 theorem](https://doi.org/10.1007/s00454-002-2898-x) gives its finiteness.

## Lower bound

Use the following eighteen homogeneous rows \((X,Y,W)\) for the points \((X/W,Y/W)\), all \(W>0\).

~~~text
0 0 1
0 1 100001
-7377 1 122945
-14604 1 145436
-32133 1 200001
-40975 1 1
-51356 1 15525
-57601 1 24856
-59933 1 28325
-63919 1 34213
-68509 1 49104
-71070 1 47203
-78707 1 63928
-83806 1 64061
-85903 1 70464
-93540 1 93741
-96494 1 93606
-100000 1 100001
~~~

The smallest absolute determinant is 2,097. The triangle occupancy histogram is \((305,277,87,147)\) for zero through three interior points. Of all 18,564 six-subsets, 1,460 are in convex position and every one contains a point in its interior. These checks use integer determinant signs only.

## Upper bound

Specialize the accompanying orientation encoding from *The empty hexagon or seven-vertex pseudo-triangle threshold (2010)* to nineteen points, with a capacity of **three** interior points per triangle and no pseudo-triangle clauses. These assumptions force the same chart normalization and alternating-triangle conditions used there: an exposed pivot is sent to positive vertical infinity, and an empty alternating triangle in a convex hexagon can be completed to an empty hexagon by shrinking its three ears, as in [Heule–Scheucher, §4.1](https://arxiv.org/html/2403.00737v1#S4.SS1).

The chart's ordinary six-cap is forbidden directly by the occupancy bound: its extreme vertices together with the pivot span a triangle having the four other cap vertices inside. This upper-bound proof does not use Bhattacharya and Das's pseudo-triangle theorem. Every 3-convex set without a 6-hole therefore satisfies the necessary formula. The formula has 27,219 variables and 157,802 clauses and is unsatisfiable. A consecutive block in generic projection order transfers the threshold from nineteen to every larger size.

## Replay

Run `python3 verify.py witness` and `python3 verify.py cnf > n36.cnf`. PicoSAT 965 produces an ASCII RUP refutation with 54,157 lines, including the empty clause. After removing PicoSAT's `%RUPD32` header, DRAT-trim in forward RUP-only mode verified the entire refutation with zero RAT lemmas.

- DIMACS SHA-256: `c24aae1a8a44ee69fac06aec409644e6ae82ed42577126673f170558c777fda9`.
- ASCII RUP SHA-256: `44308eda9c9d5a73361d9c7b1b92e952fccbab7b296679801a99438cadfe4c35`.
- XZ-compressed RUP SHA-256 (Python lzma preset 6): `f7936f77a2a143cc52e74d9f3560c7ede0e07c1bcab022c4d16295987700c0c9`.

**AI usage.** Posted by Alexey Kravatskiy. OpenAI Dot with Astra 6.3 Max assistance was used in the derivation, coordinate search, checks and draft. Not formalized in Lean.
