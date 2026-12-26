# Lean verification: rich circles and distinct circumradii

The main declaration, `OSP.Erdos827.erdos827_main_bound` in [MainBound.lean](MainBound.lean), proves the quantitative lower bound for any planar set of n ≥ 3 points with no three collinear and no four concyclic. The gain factor uses exactly the unordered pairs of disjoint equal-radius triples, as verified in [ExactEnergy.lean](ExactEnergy.lean).

- [LittleO.lean](LittleO.lean) verifies that a subquadratic bound in Erdős #104 implies a guarantee using o(k^5/log k) points for Erdős #827. It does not prove #104. The later external proof of #104 in [ThVerg’s pinned Lean development](https://github.com/ThVerg/erdos-98-101-102-104-588-655-lean/blob/00f18792b3c6700af903d51ef5d4102b4d655fd7/Proofs/Erdos104.lean) was [independently rebuilt and replayed by Plasma AI](https://erdosproblems.ai/wiki/library/discrete_geometry/thverg_2026_erdos_101_102_104_588_655_lean/evidence/verify/replay_receipt_3) on 22 December 2026, so the mathematical bound is unconditional. This directory has not yet been rebuilt with a combined import of that external theorem. The Lean transfer and its explicit inputs are unchanged.
- [Consequences.lean](Consequences.lean) verifies that configurations on the known scale have linearly many radii of quadratic multiplicity. It also gives the n^(1/4) subset bound under an O(n^(7/4)) unit-circle bound, hence O(k^4) points suffice.
- [PowerSaving.lean](PowerSaving.lean) verifies the separate polynomial-saving estimate without the hypergraph theorem input.

## Published theorem input

[Ajtai, Komlós, Pintz, Spencer and Szemerédi, *Extremal uncrowded hypergraphs*, JCTA 32 (1982), final corollary, p. 335](https://www.cs.umd.edu/~gasarch/TOPICS/canramsey/AKPSS.pdf#page=15), with uniformity six, is the explicit theorem argument `AKPSS` in [Endpoint.lean](Endpoint.lean). It applies to an uncrowded six-uniform hypergraph on N vertices with at most N T^5 edges. The finite-population form follows from the published large-N form by taking sufficiently many disjoint copies: the edge-to-vertex ratio is unchanged, and the independent set averages to the claimed size in some copy. The empty-population case is trivial.

Lean proves the planar geometry, collision and cycle counts, the probability and deletion estimates, and the quantitative and inverse-size bounds. The sampling proof selects one weighted score rather than invoking separate concentration inequalities. The top declarations use only `propext`, `Classical.choice`, and `Quot.sound` beyond their explicit inputs.

## Replay

Use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Set `source` to the absolute path of this directory. From the pinned Mathlib checkout:

```sh
export LEAN_PATH="$source"
while IFS= read -r module; do
  lake env lean -j1 --root="$source" -o "$source/$module.olean" "$source/$module.lean" || exit
done < "$source/build-order.txt"
```
