import Base
import Split
import Sections
import Distinct
import Moments
import Mark
import Leaders
import Segments
import Assembly
import Limits
import Bound
import Subseq
import Block
import TypeLaw
import Ranks
import GoodTypes
import Tails
import StrictRanks
import IndependentLaw
import IntervalLaw
import Result

#print axioms ZR.MOrder
#print axioms ZR.iid
#print axioms ZR.greatAt
#print axioms ZR.leastAt
#print axioms ZR.G
#print axioms ZR.L
#print axioms ZR.C
#print axioms ZR.a
#print axioms ZR.b
#print axioms ZR.c
#print axioms ZR.greatAt_meas
#print axioms ZR.leastAt_meas
#print axioms ZR.G_meas
#print axioms ZR.L_meas
#print axioms ZR.C_meas
#print axioms ZR.pairOrder
#print axioms ZR.coordOrder
#print axioms ZR.realOrder
#print axioms ZR.prob_bounds
#print axioms ZR.a_bounds
#print axioms ZR.b_bounds
#print axioms ZR.c_bounds
#print axioms ZR.mp_real
#print axioms ZR.mp_prod
#print axioms ZR.split1
#print axioms ZR.split2
#print axioms ZR.split1_mp
#print axioms ZR.split2_mp
#print axioms ZR.pair_mp
#print axioms ZR.iid_all
#print axioms ZR.fiber_real
#print axioms ZR.iid_perm_mp
#print axioms ZR.iid_map
#print axioms ZR.below
#print axioms ZR.above
#print axioms ZR.between
#print axioms ZR.p
#print axioms ZR.q
#print axioms ZR.h
#print axioms ZR.below_meas
#print axioms ZR.above_meas
#print axioms ZR.between_meas
#print axioms ZR.between_joint
#print axioms ZR.p_meas
#print axioms ZR.q_meas
#print axioms ZR.h_meas
#print axioms ZR.p_bounds
#print axioms ZR.q_bounds
#print axioms ZR.h_bounds
#print axioms ZR.h_lower
#print axioms ZR.h_zero
#print axioms ZR.diagonal_meas
#print axioms ZR.diagonal_null
#print axioms ZR.pair_null
#print axioms ZR.inj_ae
#print axioms ZR.event_sum
#print axioms ZR.dual
#print axioms ZR.great_unique
#print axioms ZR.least_unique
#print axioms ZR.great_single
#print axioms ZR.both_single
#print axioms ZR.a_moment
#print axioms ZR.b_moment
#print axioms ZR.both_union
#print axioms ZR.both_unique
#print axioms ZR.c_moment
#print axioms ZR.U
#print axioms ZR.markRel
#print axioms ZR.markOrder
#print axioms ZR.project
#print axioms ZR.mark_great
#print axioms ZR.mark_least
#print axioms ZR.mark_both
#print axioms ZR.project_mp
#print axioms ZR.a_mark
#print axioms ZR.b_mark
#print axioms ZR.c_mark
#print axioms LeadersScalar.tangent
#print axioms LeadersScalar.sandwich
#print axioms LeadersScalar.geom
#print axioms LeadersScalar.splitMoment
#print axioms LeadersScalar.moment
#print axioms LeadersScalar.A
#print axioms LeadersScalar.B
#print axioms LeadersScalar.C
#print axioms LeadersScalar.sample
#print axioms LeadersScalar.segment_extrema
#print axioms ZR.assembled
#print axioms LeadersScalar.lower_limit
#print axioms ZR.marked_bound
#print axioms ZR.full_bound
#print axioms ZR.lower_liminf
#print axioms ZR.order_property
#print axioms LeadersScalar.no_top
#print axioms ZR.prodOrder
#print axioms ZR.blocks
#print axioms ZR.blocks_mp
#print axioms ZR.chosen
#print axioms ZR.chosen_meas
#print axioms ZR.chosen_disj
#print axioms ZR.chosen_union
#print axioms ZR.topEvent
#print axioms ZR.singleton_meas
#print axioms ZR.topEvent_meas
#print axioms ZR.topEvent_prob
#print axioms ZR.block_lower
#print axioms ZR.real_great
#print axioms ZR.typeU
#print axioms ZR.radU
#print axioms ZR.typeLaw
#print axioms ZR.typeMass
#print axioms ZR.typeMassReal
#print axioms ZR.radU_ae
#print axioms ZR.typeLaw_ae
#print axioms ZR.type_perm_mp
#print axioms ZR.point
#print axioms ZR.point_meas
#print axioms ZR.segLaw
#print axioms ZR.point_mp
#print axioms ZR.Obs
#print axioms ZR.radii
#print axioms ZR.relabel
#print axioms ZR.radii_label
#print axioms ZR.seg_range
#print axioms ZR.rank_spec
#print axioms ZR.missing
#print axioms ZR.bad
#print axioms ZR.missing_ms
#print axioms ZR.bad_ms
#print axioms ZR.missing_prob
#print axioms ZR.bad_limit
#print axioms ZR.nice
#print axioms ZR.ranks_exist
#print axioms ZR.TopAtom
#print axioms ZR.tail_law
#print axioms ZR.TPerm
#print axioms ZR.swA
#print axioms ZR.swB
#print axioms ZR.pullE
#print axioms ZR.mp_pull
#print axioms ZR.ind
#print axioms ZR.ind_bds
#print axioms ZR.count_err
#print axioms ZR.rank_counts
#print axioms ZR.seg_limits
#print axioms ZR.maxMoment
#print axioms ZR.maxMoment_nonneg
#print axioms ZR.pair_bound
#print axioms ZR.maxMoment_zero
#print axioms ZR.pair_noTop
#print axioms ZR.coordLaw
#print axioms ZR.coordPair_mp
#print axioms ZR.coord_pair_bound
#print axioms ZR.coord_positive_pair
#print axioms ZR.coord_to_blocks
#print axioms ZR.tail_atom
#print axioms ZR.coord_positive_of_exception
#print axioms ZR.coord_zero
#print axioms ZR.coord_criterion
#print axioms ZR.top_hit_lower
#print axioms ZR.top_leader_limit
#print axioms ZR.finite_support_atom
#print axioms ZR.finite_block
#print axioms ZR.atom
#print axioms ZR.infiniteLaw
#print axioms ZR.atom_inj
#print axioms ZR.atom_le
#print axioms ZR.atom_mass
#print axioms ZR.infinite_support
#print axioms ZR.infinite_top
#print axioms ZR.infinite_counterexample
#print axioms ZR.swap_leader
#print axioms ZR.finite_block_literal
#print axioms ZR.noTop_unbounded
#print axioms ZR.unbounded_pair
#print axioms ZR.uniform01
#print axioms ZR.uniform01_closed
#print axioms ZR.branch
#print axioms ZR.combine
#print axioms ZR.combine_meas
#print axioms ZR.branch_meas
#print axioms ZR.branch_affine
#print axioms ZR.branch_partition
#print axioms ZR.branch_disj
#print axioms ZR.combine_mp
#print axioms ZR.parameter
#print axioms ZR.parameter_meas
#print axioms ZR.parameter_combine
#print axioms ZR.parameter_mp
#print axioms ZR.curve
#print axioms ZR.curve_meas
#print axioms ZR.curve_law
#print axioms ZR.parameter_dom
#print axioms ZR.point_inj
#print axioms ZR.curve_injective
#print axioms ZR.curve_bounded
#print axioms ZR.euclidean_full_bound
#print axioms ZR.euclidean_order_property
#print axioms ZR.interval_counterexample
#print axioms ZR.strict_product_failure
#print axioms ZR.independent_exact
#print axioms ZR.literal_infinite_failure
#check @ZR.full_bound
#check @ZR.lower_liminf
#check @ZR.order_property
#check @ZR.euclidean_full_bound
#check @ZR.euclidean_order_property
#check @ZR.seg_limits
#check @ZR.curve_law
#check @ZR.curve_injective
#check @ZR.interval_counterexample
#check @ZR.strict_product_failure
#check @ZR.coord_criterion
#check @ZR.independent_exact
#check @ZR.finite_block_literal
#check @ZR.unbounded_pair
#check @ZR.infinite_counterexample
#check @ZR.literal_infinite_failure
