import Core
import PolyBase
import PolyODE
import BasicTrig
import Scalar
import Threshold
import SignCross
import Compare
import Even
import FirstPair
import FiniteCert1
import FiniteCert2
import FiniteData
import Rescale
import Source
import VirialCalc
import Virial
import TestPoly
import LowerBound
import Tail
import FiniteOrder
import EvenFinal
import Result
import Normalize

#print axioms Tk.pot
#print axioms Tk.weight
#print axioms Tk.Sol
#print axioms Tk.pot_deriv
#print axioms Tk.Sol.cv
#print axioms Tk.Sol.cp
#print axioms Tk.Sol.den_pos
#print axioms Tk.Sol.v_nonneg
#print axioms Tk.Sol.pot_pos
#print axioms Tk.Sol.pot_cont
#print axioms Tk.Sol.weight_cont
#print axioms Tk.Sol.weight_nonneg
#print axioms Tk.Sol.weight_pos
#print axioms Tk.Sol.flux_deriv
#print axioms Tk.Sol.p_neg
#print axioms Tk.coeffQ
#print axioms Tk.coeffR
#print axioms Tk.poly
#print axioms Tk.F
#print axioms Tk.coeffR_zero
#print axioms Tk.coeffR_succ
#print axioms Tk.coeffR_recur
#print axioms Tk.coeffR_vanish
#print axioms Tk.poly_coeff
#print axioms Tk.F_zero
#print axioms Tk.F_eval
#print axioms Tk.F_deriv
#print axioms Tk.F_second
#print axioms Tk.poly_ode
#print axioms Tk.F_ode
#print axioms TkScalar.increase
#print axioms TkScalar.cos_upper
#print axioms TkScalar.sin_upper
#print axioms TkScalar.gap
#print axioms TkScalar.H
#print axioms TkScalar.pi2
#print axioms TkScalar.small
#print axioms TkScalar.bounds
#print axioms TkScalar.slope
#print axioms TkScalar.dH
#print axioms TkScalar.slopes
#print axioms TkScalar.compare
#print axioms TkScalar.threshold_aux
#print axioms TkScalar.threshold
#print axioms TkScalar.rescale_H
#print axioms TkScalar.rise
#print axioms TkScalar.cross_nonneg
#print axioms TkScalar.contradiction
#print axioms Tk.wr267
#print axioms Tk.dw267
#print axioms Tk.rr267
#print axioms Tk.dwr267
#print axioms Tk.ratio267
#print axioms Tk.compare_roots
#print axioms TkScalar.diffE
#print axioms TkScalar.ddiffE
#print axioms TkScalar.halfpos
#print axioms TkScalar.diffEpos
#print axioms TkScalar.sinratio
#print axioms TkScalar.first_pair
#print axioms Tk.low1
#print axioms Tk.up1
#print axioms Tk.low2
#print axioms Tk.up2
#print axioms Tk.low3
#print axioms Tk.up3
#print axioms Tk.low4
#print axioms Tk.up4
#print axioms Tk.low5
#print axioms Tk.up5
#print axioms Tk.low6
#print axioms Tk.up6
#print axioms Tk.low7
#print axioms Tk.up7
#print axioms Tk.low8
#print axioms Tk.up8
#print axioms Tk.low9
#print axioms Tk.up9
#print axioms Tk.L
#print axioms Tk.U
#print axioms Tk.L_pos
#print axioms Tk.U_pos
#print axioms Tk.L_positive
#print axioms Tk.U_negative
#print axioms Tk.FirstRoot
#print axioms Tk.F_cont
#print axioms Tk.first_pos
#print axioms Tk.vPoly
#print axioms Tk.v_eval
#print axioms Tk.v_deriv_eval
#print axioms Tk.v_deriv2_eval
#print axioms Tk.oddC
#print axioms Tk.v_ode
#print axioms Tk.solPoly
#print axioms Tk.vertex
#print axioms Tk.Qentry
#print axioms Tk.Positive
#print axioms Tk.rho
#print axioms Tk.angle
#print axioms Tk.aN
#print axioms Tk.beta
#print axioms Tk.asc
#print axioms Tk.jac
#print axioms Tk.JacobiInput
#print axioms Tk.TkachevInput
#print axioms Tk.jac_bridge
#print axioms Tk.raw_root_iff
#print axioms Tk.root_data
#print axioms Tk.angle_pos
#print axioms Tk.angle_lt_pi
#print axioms Tk.sin_angle_pos
#print axioms Tk.aN_pos
#print axioms Tk.beta_pos
#print axioms Tk.beta_sq
#print axioms Tk.potSlope
#print axioms Tk.pot_balance
#print axioms Tk.J1
#print axioms Tk.J3
#print axioms Tk.integrand1
#print axioms Tk.integrand3
#print axioms Tk.J1_deriv
#print axioms Tk.J3_deriv
#print axioms Tk.integrand1_eq
#print axioms Tk.integrand3_le
#print axioms Tk.J1_cont
#print axioms Tk.J3_cont
#print axioms Tk.slope_cont
#print axioms Tk.int3_cont
#print axioms Tk.weight_mass_pos
#print axioms Tk.virial_one
#print axioms Tk.virial_three
#print axioms Tk.moment
#print axioms Tk.testC
#print axioms Tk.testPoly
#print axioms Tk.testV
#print axioms Tk.testP
#print axioms Tk.testQ
#print axioms Tk.test_dv
#print axioms Tk.test_dp
#print axioms Tk.test_pos
#print axioms Tk.test_residual
#print axioms Tk.testC_pos
#print axioms Tk.test_residual_neg
#print axioms Tk.pot_small
#print axioms Tk.refW
#print axioms Tk.refW_deriv
#print axioms Tk.first_lower
#print axioms Tk.oddN
#print axioms Tk.odd_root
#print axioms Tk.oddSol
#print axioms Tk.oddC_eq
#print axioms Tk.angle_small
#print axioms Tk.angle_odd_lt
#print axioms Tk.tail_odd
#print axioms Tk.oddIdx
#print axioms Tk.root_bounds
#print axioms Tk.loT
#print axioms Tk.hiT
#print axioms Tk.loS
#print axioms Tk.hiS
#print axioms Tk.sin_enclose
#print axioms Tk.loS_pos
#print axioms Tk.beta_bounds
#print axioms Tk.finite_gaps
#print axioms Tk.finite_odd
#print axioms Tk.first_odd
#print axioms Tk.EvenScaleInput
#print axioms Tk.even_step
#print axioms Tk.even_final
#print axioms Tk.odd_step
#print axioms Tk.odd_monotone
#print axioms Tk.both_parities
#print axioms Tk.asc267_tail
#print axioms Tk.asc267_head
#print axioms Tk.asc267_two
#print axioms Tk.coeff267
#print axioms Tk.normalize267
#print axioms Tk.ClassicalJacobiInput
#print axioms Tk.JacobiInput.of_classical
#print axioms Tk.odd_monotone_classical
#print axioms Tk.both_parities_classical
#check @Tk.odd_monotone_classical
#check @Tk.both_parities_classical
#check @Tk.normalize267
#check @Tk.coeff267
#check @Tk.JacobiInput.of_classical
#check @Tk.ClassicalJacobiInput
#check @Tk.odd_monotone
#check @Tk.both_parities
#check @Tk.odd_step
#check @Tk.even_final
#check @Tk.tail_odd
#check @Tk.finite_odd
#check @Tk.first_odd
#check @Tk.root_data
#check @Tk.compare_roots
#check @Tk.moment
#check @Tk.first_lower
#check @Tk.weight_mass_pos
#check @Tk.TkachevInput
#check @Tk.EvenScaleInput
