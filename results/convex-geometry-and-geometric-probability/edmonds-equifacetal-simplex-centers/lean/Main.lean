import Orbit
import GeometryBase
import Extend
import Facets
import FeatureCenters
import Interpolation
import FixedPoints
import Answers
import MetricScope
import Height
import Gram
import Power
import Gradient
import GraphCertData
import GraphPD
import GraphCert
import Perimeter
import GraphGeometry
import GraphExample
import UniformLiteral
import Degenerate
import Global
import ExactScope

#print axioms Edmonds.WMat
#print axioms Edmonds.AutoW
#print axioms Edmonds.M
#print axioms Edmonds.P
#print axioms Edmonds.wvec
#print axioms Edmonds.enc
#print axioms Edmonds.bperm
#print axioms Edmonds.orbitPoly
#print axioms Edmonds.Test
#print axioms Edmonds.feat
#print axioms Edmonds.enc_eval
#print axioms Edmonds.mem_bperm
#print axioms Edmonds.card_bperm
#print axioms Edmonds.orbit_degree
#print axioms Edmonds.feat_eval
#print axioms Edmonds.grid
#print axioms Edmonds.grid_card
#print axioms Edmonds.grid_mem
#print axioms Edmonds.poly_grid
#print axioms Edmonds.orbit_equal
#print axioms Edmonds.project_match
#print axioms Edmonds.exact_match
#print axioms Edmonds.feat_sep
#print axioms Edmonds.feat_relabel
#print axioms Edmonds.feat_orbit
#print axioms Edmonds.feat_nonneg
#print axioms Edmonds.VSpace
#print axioms Edmonds.Auto
#print axioms Edmonds.Transitive
#print axioms Edmonds.Equifacetal
#print axioms Edmonds.Similar
#print axioms Edmonds.Domain
#print axioms Edmonds.Center
#print axioms Edmonds.Fixed
#print axioms Edmonds.comb
#print axioms Edmonds.gw
#print axioms Edmonds.bary
#print axioms Edmonds.card_pos_real
#print axioms Edmonds.gw_sum
#print axioms Edmonds.comb_in_span
#print axioms Edmonds.comb_affine
#print axioms Edmonds.comb_relabel
#print axioms Edmonds.comb_inj
#print axioms Edmonds.span_comb
#print axioms Edmonds.total
#print axioms Edmonds.W
#print axioms Edmonds.total_nonneg
#print axioms Edmonds.W_nonneg
#print axioms Edmonds.total_pos
#print axioms Edmonds.total_relabel
#print axioms Edmonds.W_relabel
#print axioms Edmonds.total_sim
#print axioms Edmonds.W_sim
#print axioms Edmonds.W_auto
#print axioms Edmonds.total_cont
#print axioms Edmonds.W_cont
#print axioms Edmonds.swapFix
#print axioms Edmonds.extendDistances
#print axioms Edmonds.degD
#print axioms Edmonds.facetD
#print axioms Edmonds.deleteD
#print axioms Edmonds.deg_uniform
#print axioms Edmonds.equi_iff_trans
#print axioms Edmonds.facet_ambient
#print axioms Edmonds.base
#print axioms Edmonds.tag
#print axioms Edmonds.tag_nonneg
#print axioms Edmonds.tag_relabel
#print axioms Edmonds.tag_sim
#print axioms Edmonds.tag_equiv
#print axioms Edmonds.tag_cont
#print axioms Edmonds.center_weights
#print axioms Edmonds.bary_center
#print axioms Edmonds.posWt
#print axioms Edmonds.denWt
#print axioms Edmonds.wt
#print axioms Edmonds.testCenter
#print axioms Edmonds.posWt_pos
#print axioms Edmonds.denWt_pos
#print axioms Edmonds.wt_sum
#print axioms Edmonds.denWt_relabel
#print axioms Edmonds.wt_relabel
#print axioms Edmonds.wt_sim
#print axioms Edmonds.wt_cont
#print axioms Edmonds.test_center
#print axioms Edmonds.test_eq_bary_iff
#print axioms Edmonds.family
#print axioms Edmonds.family_center
#print axioms Edmonds.finite_family_transitive
#print axioms Edmonds.lag
#print axioms Edmonds.lag_cont
#print axioms Edmonds.lag_same
#print axioms Edmonds.lag_other
#print axioms Edmonds.interpolate
#print axioms Edmonds.tag_interpolate
#print axioms Edmonds.qWt
#print axioms Edmonds.qCenter
#print axioms Edmonds.qWt_sum
#print axioms Edmonds.qWt_relabel
#print axioms Edmonds.qWt_sim
#print axioms Edmonds.qWt_cont
#print axioms Edmonds.q_center
#print axioms Edmonds.qCenter_at
#print axioms Edmonds.IsoCenter
#print axioms Edmonds.center_iso
#print axioms Edmonds.iso_fixed
#print axioms Edmonds.fixed_weights
#print axioms Edmonds.realize_fixed
#print axioms Edmonds.center_values
#print axioms Edmonds.transitive_fixed
#print axioms Edmonds.unique_transitive
#print axioms Edmonds.version1
#print axioms Edmonds.version2
#print axioms Edmonds.fixed_point_characterization
#print axioms Edmonds.MetricCenter
#print axioms Edmonds.MetricFixed
#print axioms Edmonds.agree_tuple
#print axioms Edmonds.metric_center_iff
#print axioms Edmonds.metric_fixed_iff
#print axioms Edmonds.metric_v1
#print axioms Edmonds.metric_v2
#print axioms Edmonds.metric_characterization
#print axioms Edmonds.gradient_height
#print axioms Edmonds.equal_gradient_height
#print axioms Edmonds.realize
#print axioms Edmonds.power_inverse
#print axioms Edmonds.power_diag
#print axioms Edmonds.inverse_rows
#print axioms Edmonds.gram_gradient
#print axioms Edmonds.Cert.J
#print axioms Edmonds.Cert.az
#print axioms Edmonds.Cert.tab
#print axioms Edmonds.GraphData
#print axioms Edmonds.GraphData.nonneg
#print axioms Edmonds.GraphData.col
#print axioms Edmonds.GraphData.rowVec
#print axioms Edmonds.quad_graph
#print axioms Edmonds.graph_pd
#print axioms Edmonds.graph_realize
#print axioms Edmonds.Cert.az_sym
#print axioms Edmonds.Cert.az_loop
#print axioms Edmonds.Cert.az_bin
#print axioms Edmonds.Cert.az_row
#print axioms Edmonds.Cert.tab_zero
#print axioms Edmonds.Cert.tab_step
#print axioms Edmonds.Cert.tab_pow
#print axioms Edmonds.Cert.tab_poly
#print axioms Edmonds.Cert.tab_diag0
#print axioms Edmonds.Cert.tab_diag
#print axioms Edmonds.Cert.az_poly
#print axioms Edmonds.Cert.az_walk
#print axioms Edmonds.Cert.clique
#print axioms Edmonds.Cert.neighbor0
#print axioms Edmonds.Cert.no_clique0
#print axioms Edmonds.edgeW
#print axioms Edmonds.VertexUniform
#print axioms Edmonds.graph_uniform
#print axioms Edmonds.oppWeight
#print axioms Edmonds.PerimPoint
#print axioms Edmonds.uniform_opp
#print axioms Edmonds.perim_bary
#print axioms Edmonds.bary_centroid
#print axioms Edmonds.GraphTransitive
#print axioms Edmonds.graph_trans
#print axioms Edmonds.T_row
#print axioms Edmonds.T_col
#print axioms Edmonds.C_row
#print axioms Edmonds.gram_equidistant
#print axioms Edmonds.graph_circumcenter
#print axioms Edmonds.graph_simplex
#print axioms Edmonds.Cert.A
#print axioms Edmonds.Cert.A_apply
#print axioms Edmonds.Cert.A_graph
#print axioms Edmonds.Cert.A_walk
#print axioms Edmonds.Cert.not_trans
#print axioms Edmonds.Cert.version3_false
#print axioms Edmonds.incidentLengths
#print axioms Edmonds.count_incident
#print axioms Edmonds.uniform_multiset
#print axioms Edmonds.comb_at_constant
#print axioms Edmonds.comb_global
#print axioms Edmonds.dist_sq_le_total
#print axioms Edmonds.total_distinct
#print axioms Edmonds.W_le_one
#print axioms Edmonds.feat_continuous
#print axioms Edmonds.tag_cont_at
#print axioms Edmonds.wt_global_bound
#print axioms Edmonds.wt_cont_at
#print axioms Edmonds.testCenter_global
#print axioms Edmonds.family_global
#print axioms Edmonds.q_bound
#print axioms Edmonds.qWt_bdd
#print axioms Edmonds.qWt_cont_at
#print axioms Edmonds.qCenter_global
#print axioms Edmonds.metric_v1_dim
#print axioms Edmonds.metric_v2_dim
#print axioms Edmonds.Cert.diag_values
#print axioms Edmonds.Cert.version3_literal
#check @Edmonds.version1
#check @Edmonds.metric_v1
#check @Edmonds.metric_v1_dim
#check @Edmonds.version2
#check @Edmonds.metric_v2
#check @Edmonds.metric_v2_dim
#check @Edmonds.metric_characterization
#check @Edmonds.fixed_point_characterization
#check @Edmonds.extendDistances
#check @Edmonds.facet_ambient
#check @Edmonds.equi_iff_trans
#check @Edmonds.family_global
#check @Edmonds.qCenter_global
#check @Edmonds.graph_simplex
#check @Edmonds.Cert.diag_values
#check @Edmonds.Cert.A_walk
#check @Edmonds.Cert.not_trans
#check @Edmonds.Cert.version3_false
#check @Edmonds.Cert.version3_literal
#check @Edmonds.uniform_multiset
#check @Edmonds.perim_bary
#print Edmonds.MetricCenter
#print Edmonds.MetricFixed
#print Edmonds.Center
#print Edmonds.Equifacetal
#print Edmonds.VertexUniform
#print Edmonds.incidentLengths
#print Edmonds.PerimPoint
#print Edmonds.GraphData
#print Edmonds.Cert.A
