import Base
import TopologyBase
import Normal
import Projection
import Triangle
import FirstLimit
import Sign
import SecondLimit
import Reflection
import Chord
import Ellipse
import Quad
import Converse
import Derivative
import Feet
import Scope
import Result
import GeneralTriangle

#print axioms Langi.V
#print axioms Langi.dot
#print axioms Langi.det
#print axioms Langi.e₁
#print axioms Langi.e₂
#print axioms Langi.perp
#print axioms Langi.dot_comm
#print axioms Langi.dot_zero
#print axioms Langi.zero_dot
#print axioms Langi.dot_add
#print axioms Langi.add_dot
#print axioms Langi.dot_smul
#print axioms Langi.smul_dot
#print axioms Langi.dot_neg
#print axioms Langi.neg_dot
#print axioms Langi.dot_sub
#print axioms Langi.sub_dot
#print axioms Langi.dot_e1
#print axioms Langi.dot_e2
#print axioms Langi.dot_self_pos
#print axioms Langi.dot_ext
#print axioms Langi.det_self
#print axioms Langi.det_add
#print axioms Langi.det_sub
#print axioms Langi.det_smul
#print axioms Langi.det_swap
#print axioms Langi.dot_perp
#print axioms Langi.perp_ne
#print axioms Langi.det_repr
#print axioms Langi.decompose
#print axioms Langi.perp_kernel
#print axioms Langi.Data
#print axioms Langi.Data.nonneg
#print axioms Langi.Data.neg
#print axioms Langi.Data.zero_iff
#print axioms Langi.Data.unit_ne
#print axioms Langi.Data.g
#print axioms Langi.Data.support
#print axioms Langi.Data.self
#print axioms Langi.Data.le
#print axioms Langi.Data.g_ne
#print axioms Langi.Data.g_unique
#print axioms Langi.Data.g_smul
#print axioms Langi.Data.g_neg
#print axioms Langi.Data.support_abs
#print axioms Langi.Data.strict_support
#print axioms Langi.Data.normalized
#print axioms Langi.Data.support_eq_ray
#print axioms Langi.Data.same_g_ray
#print axioms Langi.Data.dot_mono
#print axioms Langi.Data.coord_repr
#print axioms Langi.Data.norm_bound
#print axioms Langi.Data.difference_bound
#print axioms Langi.Data.cont
#print axioms Langi.Data.ball_lower
#print axioms Langi.Data.compact
#print axioms Langi.Data.ball_convex
#print axioms Langi.Data.ball_interior
#print axioms Langi.Data.g_cont_at
#print axioms Langi.Data.g_cont
#print axioms Langi.Data.normal_exists
#print axioms Langi.Data.normal
#print axioms Langi.Data.n_spec
#print axioms Langi.Data.npos
#print axioms Langi.Data.normal_trans
#print axioms Langi.Data.nbound
#print axioms Langi.Data.normal_unit
#print axioms Langi.Data.normal_orth
#print axioms Langi.Data.unique_normal
#print axioms Langi.Data.normal_cont
#print axioms Langi.Data.orth_smul
#print axioms Langi.Data.orth_ray
#print axioms Langi.Data.par
#print axioms Langi.Data.par_add
#print axioms Langi.Data.par_smul
#print axioms Langi.Data.par_neg
#print axioms Langi.Data.par_self
#print axioms Langi.Data.par_res
#print axioms Langi.Data.par_of_orth
#print axioms Langi.Data.par_proj
#print axioms Langi.Data.par_cont_at
#print axioms Langi.Data.indep
#print axioms Langi.Data.par_pos
#print axioms Langi.Data.ba
#print axioms Langi.Data.bc
#print axioms Langi.Data.cb
#print axioms Langi.Data.ha
#print axioms Langi.Data.hb
#print axioms Langi.Data.hc
#print axioms Langi.Data.ha_orth
#print axioms Langi.Data.ha_interior
#print axioms Langi.Data.Good
#print axioms Langi.Data.Billiard
#print axioms Langi.Data.ba_tendsto
#print axioms Langi.Data.ha_tendsto
#print axioms Langi.Data.par_tendsto
#print axioms Langi.Data.hb_tendsto
#print axioms Langi.Data.hc_tendsto
#print axioms Langi.eta
#print axioms Langi.eta_pos
#print axioms Langi.eta_lt
#print axioms Langi.eta_lim
#print axioms Langi.dot_lim
#print axioms Langi.det_ne_zero_right
#print axioms Langi.det_ne_zero_left
#print axioms Langi.Data.par_lt_one
#print axioms Langi.Data.leg_inside
#print axioms Langi.Data.ha_det
#print axioms Langi.Data.first_limit
#print axioms Langi.Data.sym_orth_unit
#print axioms Langi.Data.sign_u
#print axioms Langi.Data.sign_neg_u
#print axioms Langi.Data.par_dir_smul
#print axioms Langi.Data.scaled_leg_inside
#print axioms Langi.Data.ha_repr
#print axioms Langi.Data.vanish_combo
#print axioms Langi.Data.combo_ne
#print axioms Langi.Data.second_limit
#print axioms Langi.Data.sign_v
#print axioms Langi.Data.ha_pos
#print axioms Langi.Data.interior_ratio
#print axioms Langi.Data.refl_support_pos
#print axioms Langi.Data.pos_refl_le
#print axioms Langi.Data.refl_eq
#print axioms Langi.Data.orth_coords
#print axioms Langi.Data.axisFlip
#print axioms Langi.Data.flip_combo
#print axioms Langi.Data.reflections
#print axioms Langi.Data.chord_swap
#print axioms Langi.Data.transit_by_chords
#print axioms PlanarJohn.Plane
#print axioms PlanarJohn.quad
#print axioms PlanarJohn.JohnInput
#print axioms PlanarJohn.ellipse
#print axioms Langi.Data.B
#print axioms Langi.Data.polar
#print axioms Langi.Data.pair_bounce
#print axioms Langi.Data.atFoot
#print axioms Langi.Data.quad_billiard
#print axioms Langi.Data.line_derivative
#print axioms Langi.Data.distinct_feet
#print axioms Langi.Data.critical_bounce
#print axioms Langi.Data.Birkhoff
#print axioms Langi.Data.birkhoff_iff
#print axioms Langi.Data.projection_min
#print axioms Langi.Data.projection_unique
#print axioms Langi.Data.Critical
#print axioms Langi.Data.PedalProperty
#print axioms Langi.Data.critical_iff_billiard
#print axioms Langi.Elliptical
#print axioms Langi.langi_forward
#print axioms Langi.langi_converse
#print axioms Langi.langi_pedal
#print axioms Langi.Data.foot
#print axioms Langi.Data.foot_line
#print axioms Langi.Data.foot_line_unique
#print axioms Langi.Data.GoodAt
#print axioms Langi.Data.SameSide
#print axioms Langi.Data.side_shift
#print axioms Langi.Data.good_same_side
#print axioms Langi.Data.BounceAt
#print axioms Langi.Data.CriticalAt
#print axioms Langi.Data.goodAt_iff
#print axioms Langi.Data.footA_shift
#print axioms Langi.Data.footB_shift
#print axioms Langi.Data.footC_shift
#print axioms Langi.Data.bounce_shift
#print axioms Langi.Data.goodAt_same_side
#print axioms Langi.Data.criticalAt_iff
#print axioms Langi.Data.AllPedalProperty
#print axioms Langi.Data.allPedal_iff
#print axioms Langi.langi_pedal_all
#check Langi.langi_forward
#check Langi.langi_converse
#check Langi.langi_pedal
#check Langi.langi_pedal_all
#check Langi.Data.criticalAt_iff
#check Langi.Data.goodAt_same_side
#check Langi.Data.foot_line_unique
#check PlanarJohn.JohnInput
