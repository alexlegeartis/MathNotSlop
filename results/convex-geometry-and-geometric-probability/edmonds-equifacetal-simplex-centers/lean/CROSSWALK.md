# Note 1279: proof crosswalk

The first theorem covers Versions 1 and 2 of Edmonds’ question. The second constructs simplices from graphs; the explicit example refutes Version 3. The links below point to declarations in the same revision as this file.

| Passage in the note | Lean declarations |
|---|---|
| Definition of a center and a fixed point under ambient isometries | [`MetricCenter`](MetricScope.lean#L7) [`MetricFixed`](MetricScope.lean#L12) |
| Congruent facets and transitive symmetry | [`extendDistances`](Extend.lean#L23) [`equi_iff_trans`](Facets.lean#L30) [`facet_ambient`](Facets.lean#L63) |
| Separating vertex orbits: evaluation on a finite grid | [`poly_grid`](Orbit.lean#L59) [`exact_match`](Orbit.lean#L90) [`feat_sep`](Orbit.lean#L122) |
| The finite family: positive weights, continuity and separation | [`family_center`](FeatureCenters.lean#L119) [`finite_family_transitive`](FeatureCenters.lean#L123) |
| All fixed points: interpolation and realization | [`tag_interpolate`](Interpolation.lean#L34) [`realize_fixed`](FixedPoints.lean#L42) [`metric_characterization`](MetricScope.lean#L44) |
| Degenerate tuples: continuity beyond the original domain | [`family_global`](Global.lean#L54) [`qCenter_global`](Global.lean#L100) |
| Theorem 1: unique center and finite-list criteria | [`metric_v1_dim`](ExactScope.lean#L8) [`metric_v2_dim`](ExactScope.lean#L11) |
| Theorem 2: realizing the graph by squared distances | [`graph_pd`](GraphPD.lean#L39) [`graph_realize`](GraphPD.lean#L58) [`graph_simplex`](GraphGeometry.lean#L65) |
| Constant inverse diagonal and equal altitudes | [`power_diag`](Power.lean#L29) [`gram_gradient`](Gradient.lean#L8) [`equal_gradient_height`](Height.lean#L41) |
| Circumcenter, perimeter centers and incident edge lengths | [`graph_circumcenter`](GraphGeometry.lean#L56) [`perim_bary`](Perimeter.lean#L51) [`uniform_multiset`](UniformLiteral.lean#L22) |
| The explicit graph: walk counts and failure of vertex transitivity | [`az_walk`](GraphCert.lean#L34) [`no_clique0`](GraphCert.lean#L54) [`not_trans`](GraphExample.lean#L23) |
| Application: the eleven-dimensional simplex | [`diag_values`](ExactScope.lean#L19) [`version3_literal`](ExactScope.lean#L26) |

**Scope.** The dimension parameter in the first two statements is shifted: a simplex with `d + 2` vertices has dimension `d + 1`. The last statement uses an 11-simplex in 12-dimensional Euclidean space. It makes no claim of minimality.

**Proof revision.** The revised proof uses finite-grid interpolation to distinguish orbits and a polynomial in the adjacency matrix to obtain the inverse. The formalization checks this route, not the earlier argument. No external mathematical propositions are taken as hypotheses beyond the definitions and assumptions in the statements.
