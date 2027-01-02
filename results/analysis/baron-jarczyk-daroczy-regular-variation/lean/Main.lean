import Base
import Kernel
import LogMoment
import Period
import Approx
import Phase
import Iterate
import RVCore
import Limit
import Harmonic
import Decrease
import Index
import Telescope
import Necessary
import Solution
import MonotoneSol
import Result

#print axioms Dar.wt
#print axioms Dar.jump
#print axioms Dar.Equation
#print axioms Dar.Positive
#print axioms Dar.Bounded
#print axioms Dar.wt_eq
#print axioms Dar.jump_pos
#print axioms Dar.jump_min
#print axioms Dar.jump_square
#print axioms Dar.wt_nonneg
#print axioms Dar.wt_sum
#print axioms Dar.ratio_zero
#print axioms Dar.wt_summable
#print axioms Dar.wt_tsum
#print axioms Dar.wt_cont
#print axioms Dar.jump_cont
#print axioms Dar.jump_log
#print axioms Dar.K
#print axioms Dar.Kpart
#print axioms Dar.K_summable_local
#print axioms Dar.K_summable
#print axioms Dar.K_bound_local
#print axioms Dar.K_bound
#print axioms Dar.K_sub
#print axioms Dar.K_diff
#print axioms Dar.K_const
#print axioms Dar.K_mono
#print axioms Dar.K_lower
#print axioms Dar.K_tail
#print axioms Dar.partial_cont
#print axioms Dar.K_cont
#print axioms Dar.wt_log
#print axioms PeriodSupport.period_uc
#print axioms PeriodSupport.approx_period
#print axioms Dar.phase
#print axioms Dar.seed
#print axioms Dar.log_two_pos
#print axioms Dar.phase_eq
#print axioms Dar.phase_cont
#print axioms Dar.seed_cont
#print axioms Dar.seed_bound
#print axioms Dar.jump_two
#print axioms Dar.log_jump_upper
#print axioms Dar.phase_gap
#print axioms Dar.seed_defect
#print axioms Dar.iter
#print axioms Dar.iter_zero
#print axioms Dar.iter_succ
#print axioms Dar.iter_add
#print axioms Dar.iter_bound
#print axioms Dar.iter_cont
#print axioms Dar.iter_lower
#print axioms Dar.iter_contract
#print axioms Dar.iter_pull
#print axioms Dar.iter_step
#print axioms Dar.iter_tel
#print axioms Dar.iter_tail_large
#print axioms Dar.UCauchy
#print axioms Dar.iter_cauchy_defect
#print axioms Dar.RV
#print axioms Dar.Regular
#print axioms Dar.UniformInput
#print axioms Dar.PotterInput
#print axioms Dar.lim
#print axioms Dar.lim_tendsto
#print axioms Dar.lim_uniform
#print axioms Dar.lim_bound
#print axioms Dar.lim_lower
#print axioms Dar.lim_cont
#print axioms Dar.lim_harmonic
#print axioms Dar.lim_dist
#print axioms Dar.lim_defect
#print axioms Dar.seed_approx_bound
#print axioms Dar.seed_lip_cauchy
#print axioms Dar.seed_cauchy
#print axioms Dar.factor
#print axioms Dar.factor_tendsto
#print axioms Dar.factor_cont
#print axioms Dar.factor_bound
#print axioms Dar.factor_lower
#print axioms Dar.factor_harmonic
#print axioms Dar.factor_dist
#print axioms Dar.factor_lip_error
#print axioms Dar.factor_profile
#print axioms Dar.periodic_lip
#print axioms Dar.seed_drop
#print axioms Dar.index_scalar
#print axioms Dar.count
#print axioms Dar.floor_bounds
#print axioms Dar.floor_ratio
#print axioms Dar.telescope
#print axioms Dar.mult_range
#print axioms Dar.pow_range
#print axioms Dar.sum_bounds
#print axioms Dar.endpoint_ratio
#print axioms Dar.ratio_upper
#print axioms Dar.ratio_lower
#print axioms Dar.necessary_index
#print axioms Dar.normSum
#print axioms Dar.normSum_eq
#print axioms Dar.normSum_model
#print axioms Dar.model_limit
#print axioms Dar.normSum_limit
#print axioms Dar.factor_ratio
#print axioms Dar.necessary
#print axioms Dar.sol
#print axioms Dar.K_div_sum
#print axioms Dar.jump_shift
#print axioms Dar.sol_sum
#print axioms Dar.sol_equation
#print axioms Dar.sol_cont
#print axioms Dar.profile_bounds
#print axioms Dar.phase_shift
#print axioms Dar.seed_shift
#print axioms Dar.factor_shift
#print axioms Dar.sol_rv
#print axioms Dar.arg_seq_tendsto
#print axioms Dar.arg_seq_phase
#print axioms Dar.factor_values
#print axioms Dar.sol_nonreciprocal
#print axioms Dar.construction
#print axioms Dar.Decreasing
#print axioms Dar.splice
#print axioms Dar.splice_bound
#print axioms Dar.splice_drop
#print axioms Dar.jump_mono
#print axioms Dar.K_drop
#print axioms Dar.iter_drop
#print axioms Dar.splice_eventual
#print axioms Dar.sol_decreasing_lip
#print axioms Dar.sol_decreasing
#print axioms Dar.path
#print axioms Dar.path_zero
#print axioms Dar.path_succ
#print axioms Dar.path_lower
#print axioms Dar.path_pos
#print axioms Dar.path_tendsto
#print axioms Dar.path_ratio
#print axioms Dar.eq_step
#print axioms Dar.path_eq
#print axioms Dar.strict_from_RV
#print axioms Dar.construction_strict
#print axioms Dar.regular_cont
#print axioms Dar.full_family
#print axioms Dar.exampleProfile
#print axioms Dar.example_period
#print axioms Dar.example_pos
#print axioms Dar.example_smooth
#print axioms Dar.example_nonconst
#print axioms Dar.uniqueness_false
#print axioms Dar.reciprocal_equation
#print axioms Dar.slow_factor
#print axioms Dar.necessity_full
#check @Dar.construction
#check @Dar.full_family
#check @Dar.uniqueness_false
#check @Dar.construction_strict
#check @Dar.sol_decreasing_lip
#check @Dar.strict_from_RV
#check @Dar.necessary
#check @Dar.necessity_full
#check @Dar.factor_profile
#check @Dar.sol_rv
#check @Dar.sol_nonreciprocal
#check @Dar.reciprocal_equation
#check @Dar.slow_factor
#print Dar.Regular
#print Dar.UniformInput
#print Dar.PotterInput
