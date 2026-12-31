import EulerMaclaurin
import Compact
import Large
import Classification

namespace ST
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

/-- Only two explicit general classical inputs, Hermite squared norms and
Euler–Maclaurin with its Bernoulli bound. All actual application, interval
certificates and infinite tails have been checked. -/
theorem kernel_strict (em : EMOrder16) (hn : HermiteNorm) :
    StrictConcaveOn ℝ U (Real.log ∘ A) := by
  apply strict_log_concavity
  intro t ht
  by_cases hs : t≤1/2
  · exact curvature_small_of_A2 ht (A2_small em hn ht hs)
  by_cases hc : t≤6/5
  · exact curvature_small_of_A2 ht (A2_compact (by linarith) hc)
  · exact curvature_large (by linarith)

theorem mathieu_full (em : EMOrder16) (hn : HermiteNorm) :
    ∃! z : ℝ, z∈Ioo 0 1 ∧
      (Real.Gamma (1+z))^2*zeta (1+2*z)=(2*zeta 3)^z ∧
      ∀ μ>0, (Valid μ ↔ z≤μ ∧ μ≤2) :=
  classification (kernel_strict em hn)

theorem mathieu_sharp_sup (em : EMOrder16) (hn : HermiteNorm) {μ : ℝ} (hμ : 0<μ) :
    sSup (ratioSet μ)=sharp μ :=
  sharp_sup (kernel_strict em hn) hμ

theorem mathieu_nonattainment (em : EMOrder16) (hn : HermiteNorm)
    {μ x : ℝ} (hμ : 0<μ) (hμ1 : μ≠1) (hx : 0<x) :
    ratio μ x<sharp μ :=
  sharp_not_attained (kernel_strict em hn) hμ hμ1 hx

end
end ST

#check ST.Valid
#check ST.sharp
#check ST.mathieu_full
#check ST.mathieu_sharp_sup
#check ST.mathieu_nonattainment
#print ST.EMOrder16
#print ST.HermiteNorm
#print axioms ST.mathieu_full
#print axioms ST.mathieu_sharp_sup
#print axioms ST.mathieu_nonattainment
#print axioms ST.kernel_strict
#print axioms ST.A2_small
#print axioms ST.A2_compact
#print axioms ST.curvature_large
#print axioms ST.H_rodrigues
#print axioms ST.hd16_L1_bound
#print axioms ST.fd_A2
#print axioms ST.A2_tsum
#print axioms ST.classification
#print axioms ST.sharp_isLUB
#print axioms ST.valid_equiv_ratio

