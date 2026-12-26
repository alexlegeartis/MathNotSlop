# Proof and provenance

The self-contained proof in note.tex is the primary mathematical document.

1. A nonminimum entry of a {1234,1243}-avoider has at most one larger entry later, hence is the largest or second largest remaining residual label. Current-minimum decreases yield up-runs; each position yields a down-step. The second choice is encoded by marking a double-descent down-step starting at height at least two. At residual position j, current minimum r, exactly m−r−j+2 residual labels exceed r; this is precisely the height. The inverse reconstructs prescribed minima and uses the selected residual rank at every step.
2. The contour tree has marks on edges leading to nonleaf vertices and none incident to root. First-child/next-sibling binary encoding makes these marks internal left edges away from right spine. Contract marked left chains into nodes with degree ≥2; the unique left-comb expansion is inverse. Delete right spine and terminal leaf to get a nonempty ordered forest with m leaves. Attach component trees successively to reconstruct the spine exactly.
3. An ordered tree without unary internal nodes maps to a little Schröder path: leaf→empty; node with k children maps to U P1 H P2 H … H P_(k−1) D P_k with k−2 interior separators. Inverse split at first return, then ground H separators inside. Separating forest component paths by H at ground gives semilength m−1 and a unique inverse by splitting at ground H.

## Exact finite diagnostic

Independent exhaustive permutation generation and independent recursive Schröder generation gave the same counts with zero duplicate images and zero inverse failures:

| Permutation size | Path semilength | Count |
|---:|---:|---:|
|1|0|1|
|2|1|2|
|3|2|6|
|4|3|22|
|5|4|90|
|6|5|394|
|7|6|1806|
|8|7|8558|

The diagnostic is not used in the proof. The map does not intertwine inversion and path reflection; the size-four involution 2134 is a counterexample to equivariance.

## Related work and review

Original source FPSAC 2007 p8 asks the unrestricted alternative explicitly. The direct symmetric-involution map is already in Deng–Dukes–Mansour–Wu 2009 Theorem 2.1. Mansour–Shattuck 2023 Theorem 2 derives the first-letter refinement for this class by recurrence; Theorem 3 gives a left-to-right-minima-preserving map from Av(1342,1432), not a direct path map. Known enumeration and standard tree operations credited. Full Left to Solve 91,152 rows had no exact title/id match; current MathNotSlop catalogue no duplicate found. Recent targeted search found no matching direct ordinary construction, not a proof of absolute priority. Root independent mathematical audit passed.

No prize, no new count claim for the symmetric question, no human or formal verification asserted.

