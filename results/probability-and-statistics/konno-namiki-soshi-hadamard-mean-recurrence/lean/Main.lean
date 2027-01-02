import Algebra
import Walk
import Expectation
import RealCoin
import Original
import Fourier
import Rotation
import Trig
import Integral
import Conv
import PowerUnique
import Entry
import GaugeForm
import Endpoints
import Correlation
import Average
import Gauge
import MeanGauge
import Series
import General
import LegendreSums
import ConvComplex
import ComplexSeries
import Asymptotic
import AllAsymptotic

-- Kernel audit of public proven declarations in the checked scope.
#print axioms KNS.lift_single
#print axioms KNS.adj_single
#print axioms KNS.deriv_single
#print axioms KNS.single_mul
#print axioms KNS.coeff_single_same
#print axioms KNS.coeff_single_ne
#print axioms KNS.single_one
#print axioms KNS.laurent_induction
#print axioms KNS.adj_mul
#print axioms KNS.deriv_mul
#print axioms KNS.adj_one
#print axioms KNS.deriv_one
#print axioms KNS.adj_adj
#print axioms KNS.ct_eq
#print axioms KNS.tr_eq
#print axioms KNS.tr_cyclic
#print axioms KNS.P_adj
#print axioms KNS.Q_adj
#print axioms KNS.Z_adj
#print axioms KNS.P_mul
#print axioms KNS.Q_mul
#print axioms KNS.PQ
#print axioms KNS.QP
#print axioms KNS.P_add_Q
#print axioms KNS.P_sub_Q
#print axioms KNS.Z_sq
#print axioms KNS.Z_trace
#print axioms KNS.emb_mul
#print axioms KNS.emb_adj
#print axioms KNS.emb_deriv
#print axioms KNS.emb_one
#print axioms KNS.emb_zero
#print axioms KNS.emb_add
#print axioms KNS.emb_sub
#print axioms KNS.tr_emb
#print axioms KNS.shift_adj
#print axioms KNS.shift_left
#print axioms KNS.shift_right
#print axioms KNS.shift_deriv
#print axioms KNS.shift_left_deriv
#print axioms KNS.shift_Z_commute
#print axioms KNS.left_U
#print axioms KNS.right_U
#print axioms KNS.U_deriv
#print axioms KNS.V_sq
#print axioms KNS.U_V
#print axioms KNS.adj_pow
#print axioms KNS.left_power
#print axioms KNS.K_zero
#print axioms KNS.K_succ
#print axioms KNS.recurrence
#print axioms KNS.trace_V
#print axioms KNS.trace_K
#print axioms KNS.adj_coeff
#print axioms KNS.deriv_sum
#print axioms KNS.as_sum
#print axioms KNS.ct_product
#print axioms KNS.ct_moment
#print axioms KNS.ct_adj
#print axioms KNS.K_hermitian
#print axioms KNS.U_as_sum
#print axioms KNS.amplitude_initial
#print axioms KNS.amplitude_step
#print axioms KNS.quad_smul
#print axioms KNS.quad_gram
#print axioms KNS.normalization
#print axioms KNS.mean_quad
#print axioms KNS.real_zero
#print axioms KNS.real_one
#print axioms KNS.real_add
#print axioms KNS.real_mul
#print axioms KNS.real_smul
#print axioms KNS.real_adj
#print axioms KNS.real_sum
#print axioms KNS.real_P
#print axioms KNS.real_Q
#print axioms KNS.coeff_step
#print axioms KNS.coeff_real
#print axioms KNS.mean_real
#print axioms KNS.realCoin_real
#print axioms KNS.V_realCoin
#print axioms KNS.tr_emb_mul
#print axioms KNS.real_decomp
#print axioms KNS.projected_real_B
#print axioms KNS.full_mean_matrix
#print axioms KNS.hadamard_V
#print axioms KNS.hadamard_decomp
#print axioms KNS.hadamard_mean
#print axioms KNS.balanced_sq
#print axioms KNS.balanced_norm
#print axioms KNS.sourceMean_balanced
#print axioms KNS.original_coefficients
#print axioms KNS.original_conjecture
#print axioms KNS.wave_zero
#print axioms KNS.wave_add
#print axioms KNS.wave_adj
#print axioms KNS.eval_single
#print axioms KNS.eval_one
#print axioms KNS.eval_emb
#print axioms KNS.eval_mul
#print axioms KNS.eval_adj
#print axioms KNS.eval_pow
#print axioms KNS.Uk_formula
#print axioms KNS.Uk_left
#print axioms KNS.Uk_right
#print axioms KNS.Uk_V
#print axioms KNS.wave_cont
#print axioms KNS.eval_sum
#print axioms KNS.trace_eval
#print axioms KNS.trace_eval_cont
#print axioms KNS.integral_wave
#print axioms KNS.pi_ne
#print axioms KNS.av_trace
#print axioms KNS.av_re
#print axioms KNS.rot_add
#print axioms KNS.rot_pow
#print axioms KNS.rot_adj
#print axioms KNS.tr_rot_corr
#print axioms KNS.rot_corr
#print axioms KNS.rot_repr
#print axioms ScalarWalk.cosineGF
#print axioms ScalarWalk.sineGF
#print axioms ScalarWalk.finite_cos
#print axioms ScalarWalk.reciprocal
#print axioms ScalarWalk.weighted
#print axioms ScalarWalk.coeffA
#print axioms ScalarWalk.coeffB
#print axioms ScalarWalk.zero_head
#print axioms ScalarWalk.zero_all
#print axioms ScalarWalk.power_unique
#print axioms KNS.entry_eval
#print axioms KNS.avC_entry
#print axioms KNS.avC_shift
#print axioms KNS.avC_const_mul
#print axioms KNS.phases
#print axioms KNS.gauge_norms
#print axioms KNS.gauge_form
#print axioms KNS.coin_edges
#print axioms KNS.edge_rec
#print axioms KNS.edge_proj
#print axioms KNS.edge_diagonal
#print axioms KNS.edge_anti_B
#print axioms KNS.edge_anti
#print axioms KNS.K_increment
#print axioms KNS.corr_eq
#print axioms KNS.corr_cont
#print axioms KNS.B_step
#print axioms KNS.B_sum
#print axioms KNS.corr_one
#print axioms KNS.corr_one_real
#print axioms KNS.corr_phase
#print axioms KNS.theta_cos
#print axioms KNS.theta_sin_sq
#print axioms KNS.theta_sin_ne
#print axioms KNS.M_real_add_adj
#print axioms KNS.corr_real_formula
#print axioms KNS.period_pos
#print axioms KNS.av_const
#print axioms KNS.av_add
#print axioms KNS.av_sub
#print axioms KNS.av_mul_const
#print axioms KNS.av_const_mul
#print axioms KNS.av_abs_le_one
#print axioms KNS.av_tsum_geom
#print axioms KNS.reciprocal_double
#print axioms KNS.denom_pos
#print axioms KNS.qpoly_pos
#print axioms KNS.denom_average
#print axioms KNS.gd_mul
#print axioms KNS.gd_adj
#print axioms KNS.gd_one
#print axioms KNS.gd_smul
#print axioms KNS.phase_unit
#print axioms KNS.gd_left
#print axioms KNS.gd_right
#print axioms KNS.gd_Z
#print axioms KNS.angleWave_eq
#print axioms KNS.angleWave_comm
#print axioms KNS.phase_exp
#print axioms KNS.diag_phase
#print axioms KNS.conjugate_pow
#print axioms KNS.corr_conjugate
#print axioms KNS.gauge_UV
#print axioms KNS.gauge_corr
#print axioms KNS.wave_periodic
#print axioms KNS.corr_periodic
#print axioms KNS.av_shift
#print axioms KNS.gauge_AB
#print axioms KNS.eval_mean_step
#print axioms KNS.conjugate_mean_step
#print axioms KNS.eval_mean_gauge
#print axioms KNS.entry_periodic
#print axioms KNS.gauge_entry
#print axioms KNS.full_complex_mean_gauge
#print axioms KNS.corr_abs_real
#print axioms KNS.corr_GF_real
#print axioms KNS.corr_average_GF
#print axioms KNS.B_abs_real
#print axioms KNS.sum_B_real
#print axioms KNS.sum_A_real
#print axioms KNS.anti_B_GF
#print axioms KNS.all_coins_GF
#print axioms KNS.legendre_exact
#print axioms ComplexWalk.weighted
#print axioms ComplexWalk.coeffA
#print axioms ComplexWalk.coeffB
#print axioms ComplexWalk.cast_wt
#print axioms KNS.complexQ_avoid_cut
#print axioms KNS.complex_GF
#print axioms KNS.radicand_pos
#print axioms KNS.inner_bound
#print axioms KNS.theta_diff
#print axioms KNS.theta_deriv
#print axioms KNS.radicand_diff
#print axioms KNS.theta_deriv_diff
#print axioms KNS.theta_nondeg
#print axioms KNS.theta_smooth
#print axioms KNS.amp_smooth
#print axioms KNS.rho_avg
#print axioms KNS.B_osc
#print axioms KNS.B_asymptotic
#print axioms KNS.A_asymptotic
#print axioms KNS.all_coin_asymptotic
