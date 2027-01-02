import Base
import Model
import Moments
import Drift
import AvgBounds
import Mart
import Coin
import Tail
import Return
import Abel
import HarmLower
import CondStep
import MomentLaw
import Centered
import Escape
import Admissible
import Position
import Conclusion
import SourceWitness

#print axioms CMVW.K
#print axioms CMVW.W
#print axioms CMVW.V
#print axioms CMVW.step
#print axioms CMVW.next
#print axioms CMVW.avg
#print axioms CMVW.avg_const
#print axioms CMVW.avg_add
#print axioms CMVW.avg_sub
#print axioms CMVW.avg_mul
#print axioms CMVW.avg_mono
#print axioms CMVW.step_cases
#print axioms CMVW.step_abs
#print axioms CMVW.step_sq
#print axioms CMVW.delta_mean
#print axioms CMVW.delta_sq
#print axioms CMVW.W_nonneg
#print axioms CMVW.V_nonneg
#print axioms CMVW.lower_y
#print axioms CMVW.abs_y
#print axioms CMVW.Ω
#print axioms CMVW.Y
#print axioms CMVW.delta
#print axioms CMVW.X
#print axioms CMVW.G
#print axioms CMVW.Y_zero
#print axioms CMVW.X_zero
#print axioms CMVW.G_zero
#print axioms CMVW.Y_succ
#print axioms CMVW.X_succ
#print axioms CMVW.Y_eq
#print axioms CMVW.delta_cases
#print axioms CMVW.delta_abs
#print axioms CMVW.delta_moment2
#print axioms CMVW.X_nn
#print axioms CMVW.X_integral
#print axioms CMVW.Y_bound
#print axioms CMVW.X_bound
#print axioms CMVW.G_succ
#print axioms CMVW.G_sum
#print axioms CMVW.G_mean
#print axioms CMVW.taylor2
#print axioms CMVW.mean_le
#print axioms CMVW.contract
#print axioms CMVW.sq_step
#print axioms CMVW.sq_drift
#print axioms CMVW.sq_abs_step
#print axioms CMVW.avg_cut
#print axioms CMVW.jump
#print axioms CMVW.exc_jump
#print axioms CMVW.prob
#print axioms CMVW.prob_bounds
#print axioms CMVW.drift2
#print axioms CMVW.avg_contract
#print axioms CMVW.avg_sq_drift
#print axioms CMVW.avg_drift
#print axioms CMVW.martingale_series
#print axioms CMVW.ν
#print axioms CMVW.ν_singleton
#print axioms CMVW.μ
#print axioms CMVW.eval_meas
#print axioms CMVW.eval_law
#print axioms CMVW.eval_ind
#print axioms CMVW.pref
#print axioms CMVW.pref_meas
#print axioms CMVW.F
#print axioms CMVW.pref_F
#print axioms CMVW.eval_F
#print axioms CMVW.prefix_ind
#print axioms CMVW.eval_atom
#print axioms CMVW.step_meas
#print axioms CMVW.next_meas
#print axioms CMVW.Y_F
#print axioms CMVW.delta_F
#print axioms CMVW.X_F
#print axioms CMVW.G_F
#print axioms CMVW.Y_meas
#print axioms CMVW.X_meas
#print axioms CMVW.G_meas
#print axioms CMVW.delta_meas
#print axioms CMVW.integrable_bounded
#print axioms CMVW.X_int
#print axioms CMVW.Y_int
#print axioms CMVW.G_int
#print axioms CMVW.delta_int
#print axioms CMVW.exp_tail
#print axioms CMVW.returns_ae
#print axioms CMVW.weighted_drift
#print axioms CMVW.sum_lower
#print axioms CMVW.final_log
#print axioms CMVW.cond_coin
#print axioms CMVW.cond_step
#print axioms CMVW.z_meas
#print axioms CMVW.z_pos
#print axioms CMVW.z_bound
#print axioms CMVW.ys
#print axioms CMVW.ys_F
#print axioms CMVW.ys_meas
#print axioms CMVW.ys_bound
#print axioms CMVW.cond_Y_succ
#print axioms CMVW.exZ
#print axioms CMVW.exZ_int
#print axioms CMVW.exZ_ys_int
#print axioms CMVW.exZ_step
#print axioms CMVW.Mconst
#print axioms CMVW.Mconst_nonneg
#print axioms CMVW.moment_uniform
#print axioms CMVW.z_sq_int
#print axioms CMVW.z_sq_uniform
#print axioms CMVW.z_int
#print axioms CMVW.z_uniform
#print axioms CMVW.relative_returns
#print axioms CMVW.W_tail
#print axioms CMVW.diffW
#print axioms CMVW.qW
#print axioms CMVW.diffW_F
#print axioms CMVW.qW_F
#print axioms CMVW.qW_meas
#print axioms CMVW.diffW_meas
#print axioms CMVW.w_change_bound
#print axioms CMVW.diffW_bound
#print axioms CMVW.qW_bound
#print axioms CMVW.diffW_int
#print axioms CMVW.qW_int
#print axioms CMVW.cond_diffW
#print axioms CMVW.qW_drift
#print axioms CMVW.noise
#print axioms CMVW.Fshift
#print axioms CMVW.Fshift_apply
#print axioms CMVW.noise_F
#print axioms CMVW.noise_meas
#print axioms CMVW.noise_center
#print axioms CMVW.noise_num
#print axioms CMVW.noise_abs
#print axioms CMVW.noise_sq
#print axioms CMVW.noise_int2
#print axioms CMVW.noise_series
#print axioms CMVW.noise_conv
#print axioms CMVW.path_weighted
#print axioms CMVW.nat_shift_tendsto
#print axioms CMVW.eventual_G
#print axioms CMVW.growth
#print axioms CMVW.absolute_escape
#print axioms CMVW.counterexample
#print axioms CMVW.history
#print axioms CMVW.history_le
#print axioms CMVW.history_X
#print axioms CMVW.history_G
#print axioms CMVW.history_Y
#print axioms CMVW.hist_avg
#print axioms CMVW.law
#print axioms CMVW.hist_law
#print axioms CMVW.hist_drift
#print axioms CMVW.hist_second
#print axioms CMVW.drift_far
#print axioms CMVW.elliptic
#print axioms CMVW.transition
#print axioms CMVW.position_eval
#print axioms CMVW.transition_meas
#print axioms CMVW.hist_position
#print axioms CMVW.relative_liminf
#print axioms CMVW.not_relative_escape
#print axioms CMVW.refutes_biconditional
#print axioms CMVW.full_conclusion
#print axioms CMVW.increment_eq
#print axioms CMVW.hist_bounded
#print axioms CMVW.hist_far
#print axioms CMVW.hist_elliptic
#print axioms CMVW.hist_uniform_elliptic
#print axioms CMVW.SourceHypotheses
#print axioms CMVW.source_hypotheses
#print axioms CMVW.source_counterexample

#print CMVW.SourceHypotheses
#check CMVW.source_counterexample
#check CMVW.full_conclusion
#check CMVW.hist_position
