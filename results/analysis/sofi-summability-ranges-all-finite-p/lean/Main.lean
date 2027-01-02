import Base
import Weights
import Factor
import Multiply
import Normalize
import Cotype
import Pull
import Sep
import Signs
import Sequence
import Obstruction
import Ranges
import CotypeMean
import Lift
import Result
#print axioms Sofi.sN
#print axioms Sofi.s
#print axioms Sofi.b
#print axioms Sofi.r
#print axioms Sofi.dim
#print axioms Sofi.bp
#print axioms Sofi.rp
#print axioms Sofi.s_ge
#print axioms Sofi.s_pos
#print axioms Sofi.b_gt
#print axioms Sofi.b_lt
#print axioms Sofi.r_gt
#print axioms Sofi.b_inv
#print axioms Sofi.r_inv
#print axioms Sofi.b_conj
#print axioms Sofi.s_triple
#print axioms Sofi.dim_pos
#print axioms Sofi.bp_ge
#print axioms Sofi.rp_ge
#print axioms Sofi.bp_real
#print axioms Sofi.rp_real
#print axioms Sofi.Block
#print axioms Sofi.RBlock
#print axioms Sofi.HBlock
#print axioms Sofi.X
#print axioms Sofi.Y
#print axioms Sofi.H
#print axioms Sofi.pi_norm_rpow
#print axioms Sofi.block_pow
#print axioms Sofi.rblock_pow
#print axioms Sofi.hblock_sq
#print axioms Sofi.lp_two_sq
#print axioms Sofi.lp_two_summable
#print axioms Sofi.mkTwo
#print axioms Sofi.mkTwo_apply
#print axioms Sofi.dim_scale
#print axioms Sofi.weight_combine
#print axioms Sofi.factor
#print axioms Sofi.mulBlock
#print axioms Sofi.mulBlock_apply
#print axioms Sofi.mulBlock_bound
#print axioms Sofi.blockOp
#print axioms Sofi.blockOp_apply
#print axioms Sofi.blockOp_bound
#print axioms Sofi.mulVec
#print axioms Sofi.mulVec_apply
#print axioms Sofi.mulVec_bound
#print axioms Sofi.multiplier
#print axioms Sofi.multiplier_apply
#print axioms Sofi.multiplier_bound
#print axioms Sofi.normalize_summable
#print axioms Sofi.larger_exponent
#print axioms Sofi.SignTwo
#print axioms Sofi.no_sign_two
#print axioms Sofi.pullback
#print axioms Sofi.sep_lp
#print axioms Sofi.signUpper
#print axioms Sofi.no_hilbert
#print axioms Sofi.AbsSumming
#print axioms Sofi.AbsSumming.post
#print axioms Sofi.one_sum
#print axioms Sofi.seq_bound
#print axioms Sofi.seq_sum
#print axioms Sofi.sequenceOp
#print axioms Sofi.sequenceOp_single
#print axioms Sofi.unitX
#print axioms Sofi.unitX_norm
#print axioms Sofi.coordF
#print axioms Sofi.coordF_apply
#print axioms Sofi.coordF_unit
#print axioms Sofi.coordF_norm
#print axioms Sofi.sign_dual_bound
#print axioms Sofi.power_gap
#print axioms Sofi.dim_r_identity
#print axioms Sofi.dual_growth
#print axioms Sofi.dual_not_signTwo
#print axioms Sofi.sign_block_sum
#print axioms Sofi.sign_unit_sum
#print axioms Sofi.sign_unit_rpow
#print axioms Sofi.primal_eq
#print axioms Sofi.primal_growth
#print axioms Sofi.X_not_hilbert
#print axioms Sofi.InRange
#print axioms Sofi.RangeSeq
#print axioms Sofi.BvRangeSeq
#print axioms Sofi.InRange.image
#print axioms Sofi.HilbertBallInput
#print axioms Sofi.range_of_lift
#print axioms finite_mean_witness
#print axioms Sofi.signTwo_from_mean
#print axioms Sofi.asH
#print axioms Sofi.asH_apply
#print axioms Sofi.asH_le
#print axioms Sofi.lowW
#print axioms Sofi.lowW_pos
#print axioms Sofi.lowW_sum
#print axioms Sofi.cutoffC
#print axioms Sofi.cutoffC_ge
#print axioms Sofi.lowC_bound
#print axioms Sofi.divideBlock
#print axioms Sofi.divideBlock_apply
#print axioms Sofi.divideBlock_zero
#print axioms Sofi.divideBlock_low
#print axioms Sofi.divideBlock_cancel
#print axioms Sofi.divideBlock_high
#print axioms Sofi.LiftData
#print axioms Sofi.b_split
#print axioms Sofi.chooseLiftData
#print axioms Sofi.LiftData.a
#print axioms Sofi.LiftData.K
#print axioms Sofi.LiftData.a_nonneg
#print axioms Sofi.LiftData.a_pos
#print axioms Sofi.LiftData.K_nonneg
#print axioms Sofi.LiftData.liftedBlock
#print axioms Sofi.LiftData.liftBlock_bound
#print axioms Sofi.LiftData.w_zero
#print axioms Sofi.LiftData.lifted_summable
#print axioms Sofi.LiftData.z
#print axioms Sofi.LiftData.D
#print axioms Sofi.LiftData.z_le_K
#print axioms Sofi.LiftData.z_bound
#print axioms Sofi.LiftData.D_z
#print axioms Sofi.LiftData.D_bound
#print axioms Sofi.common_lift
#print axioms Sofi.GrothendieckInput
#print axioms Sofi.BvInput
#print axioms Sofi.L1SignInput
#print axioms Sofi.ReflexiveInput
#print axioms Sofi.dual_not_l1
#print axioms Sofi.X_separable
#print axioms Sofi.H_separable
#print axioms Sofi.X_reflexive
#print axioms Sofi.all_p_ranges
#print axioms Sofi.sofi_answers
#check @Sofi.X
#check @Sofi.H
#check @Sofi.InRange
#check @Sofi.RangeSeq
#check @Sofi.BvRangeSeq
#check @Sofi.AbsSumming
#check @Sofi.SignTwo
#check @Sofi.HilbertBallInput
#check @Sofi.GrothendieckInput
#check @Sofi.BvInput
#check @Sofi.L1SignInput
#check @Sofi.ReflexiveInput
#check @Sofi.common_lift
#check @Sofi.X_not_hilbert
#check @Sofi.dual_not_signTwo
#check @Sofi.dual_not_l1
#check @Sofi.X_reflexive
#check @Sofi.all_p_ranges
#check @Sofi.sofi_answers
#print Sofi.X
#print Sofi.H
#print Sofi.InRange
#print Sofi.RangeSeq
#print Sofi.BvRangeSeq
#print Sofi.AbsSumming
#print Sofi.SignTwo
#print Sofi.HilbertBallInput
#print Sofi.GrothendieckInput
#print Sofi.BvInput
#print Sofi.L1SignInput
#print Sofi.ReflexiveInput
#synth CompleteSpace Sofi.X
#synth CompleteSpace Sofi.H
#synth InnerProductSpace ℝ Sofi.H
