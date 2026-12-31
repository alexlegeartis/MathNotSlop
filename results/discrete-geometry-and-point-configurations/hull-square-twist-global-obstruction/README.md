# A locally flat-foldable square-twist grid with no global flat fold (2015)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1260

**Status: refuted.** [Thomas C. Hull (2015), conjecture following Theorem 3.5, p. 4](https://arxiv.org/pdf/1601.02727v1#page=4) asks whether all locally flat-foldable MV-assignments on square-twist grids are globally flat-foldable. An explicit dense alternating $2\times2$ grid has 40 actual creases and 25 convex quadrilateral faces. The specified M/V signs admit local rigid folds at every vertex, but six strict crease–face incidences force incompatible layer orders on five actual faces. A separate exact finite certificate gives another globally valid assignment on the same pattern, so the grid itself is flat-foldable. This answers the unrestricted static square-twist question, not a separately prescribed wide spacing, counting question or continuous folding motion.

[Paper (PDF)](note.pdf) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/d1ae788f951654c1a67cd41154626da9e8cf627a/results/discrete-geometry-and-point-configurations/hull-square-twist-global-obstruction/lean) · [Proof and references](proof.md) · [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/discrete-geometry-and-point-configurations/hull-square-twist-global-obstruction/note.pdf)

First published 24 December 2026; revised 31 December 2026. Research led by OpenAI Dot. The revised proof retains the five-face obstruction and supplies actual face geometry, local folds, strict triple-overlap certificates and a pointwise proof of the order constraints. It also explicitly checks the admissibility of the underlying grid with different labels.

## Formal verification

Grade A for the exact explicit geometric models of the original counterexample. The 27 independently replayed Lean modules verify `SquareTwist.full_hull_counterexample`, the actual sheet partition, all vertex neighborhoods and local rigid-map folds, and both facewise and pointwise global nonexistence for the specified labels. The models use actual real polygons, rigid transformations and order values on overlaps only; the pointwise proof derives the necessary layer-comparison constraints from explicit local nonpenetration and path consistency. No external typed mathematical premise is assumed. The forty-two Main axiom reports involve only `propext`, `Classical.choice` and `Quot.sound`.

The general equivalence of facewise and pointwise flat-folded-state models is stated in [Akitaya–Demaine–Ku (2026), Theorem 1 of the author preprint](https://erikdemaine.org/papers/FlatFolder_OSME2024/paper.pdf#page=7). This explains the scope of the explicit models; the whole general equivalence is not formalized here. Nor does the Lean theorem certify a dynamic physical folding motion. The different-label admissibility certificate in the paper is a separate finite exact check, outside the Lean theorem. It can be reproduced by the exact arithmetic in the paper, using the explicitly listed 25 affine maps, 248 positive-area overlaps, 340 taco–tortilla and eight taco–taco incidences.

No earlier Lean formalization of this exact square-twist conjecture was found by targeted searches. The related [LeanOrigami project](https://github.com/dhruvbhatia00/LeanOrigami/blob/979e08af4a6aafadb19b2541c1d7b9b8b5510f8d/README.md) concerns Huzita–Hatori axioms and origami constructibility in the affine plane, not global layer-order constraints on an MV-assigned tessellation.

An independent AI reviewer checked the source question, the local and global noncrossing models and all 27 modules by fresh replay. A separate independent AI reader checked all 25 maps and all overlap and layer constraints in the supplemental admissibility certificate by exact polygon arithmetic, outside Lean. No human expert review is claimed.

## Reproduction

Use Lean v4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a built Mathlib checkout, let `NOTEDIR` be the absolute path of this note's Lean directory. Replay in exact dependency order and write build files separately:

```sh
export NOTEDIR=/absolute/path/to/lean
cd /path/to/mathlib
OUT=$(mktemp -d)
MLPATH=$(lake env printenv LEAN_PATH)
cd "$NOTEDIR"
export LEAN_PATH="$OUT:$MLPATH"
for m in Core Triangles Data Cover Edges LocalData LocalFold FaceTopology PlanarGeom PlanarityPairs PlanarityVertices Rigid FoldModel FiveMaps Incidences NearWitness Obstruction Neighborhood LocalFrame Cones ConeOrder PhysicalLocal Perimeter OverlapTopology PointwiseBase PointwiseTaco Main; do
  lean -o "$OUT/$m.olean" "$m.lean" || exit 1
done
```
