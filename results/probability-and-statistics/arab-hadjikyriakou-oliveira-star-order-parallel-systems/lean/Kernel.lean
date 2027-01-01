import Base
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Set Real
namespace StarEndpoint
noncomputable section
def B (z : ℝ) := z / (1 - exp (-z))
lemma bderiv {z : ℝ} (hz : 0 < z) :
    HasDerivAt B ((1 - exp (-z) - z * exp (-z))/(1-exp (-z))^2) z := by
  have hn := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))).ne'
  have h := (hasDerivAt_id' z).div
    (((hasDerivAt_id' z).neg.exp).const_sub 1) hn
  change HasDerivAt (fun x=>x/(1-exp (-x))) _ z
  simpa [Pi.div_def] using h
lemma bmono : MonotoneOn B (Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun z hz => (bderiv hz).continuousAt.continuousWithinAt)
    (f' := fun z => (1 - exp (-z) - z * exp (-z))/(1-exp (-z))^2)
    (fun z hz => (bderiv (interior_subset hz)).hasDerivWithinAt) ?_
  intro z _
  apply div_nonneg _ (sq_nonneg _)
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp z) (Real.exp_pos (-z)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
  linarith
lemma den_pos {r t : ℝ} (hr : 0 < r) (ht : 0 < t) : 0 < exp (r*t)-1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr ht))
lemma bform {z : ℝ} (h : 0 < z) : B z = z * exp z / (exp z - 1) := by
  have hp := Real.exp_pos z
  have hq := sub_pos.mpr (Real.one_lt_exp_iff.mpr h)
  rw [B, Real.exp_neg, show 1 - (exp z)⁻¹ = (exp z - 1)/exp z by field_simp]
  field_simp
def R (s t r : ℝ) := (exp (r*s)-1)/(exp (r*t)-1)
lemma rderiv {r s t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (R s t) ((exp (r*s)*s*(exp (r*t)-1) -
      (exp (r*s)-1)*(exp (r*t)*t))/(exp (r*t)-1)^2) r := by
  change HasDerivAt (fun x=>(exp (x*s)-1)/(exp (x*t)-1)) _ r
  simpa [Pi.div_def] using ((((hasDerivAt_id' r).mul_const s).exp.sub_const 1).div
    (((hasDerivAt_id' r).mul_const t).exp.sub_const 1) (den_pos hr ht).ne')
lemma ranti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : AntitoneOn (R s t) (Ioi 0) := by
  have ht := hs.trans_le hst
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (fun r hr => (rderiv (s := s) hr ht).continuousAt.continuousWithinAt)
    (f' := fun r => (exp (r*s)*s*(exp (r*t)-1) -
      (exp (r*s)-1)*(exp (r*t)*t))/(exp (r*t)-1)^2)
    (fun r hr => (rderiv (s := s) (interior_subset hr) ht).hasDerivWithinAt) ?_
  intro r hr
  have hp : 0 < r := interior_subset hr
  have h := bmono (show r*s ∈ Ioi 0 from mul_pos hp hs)
    (show r*t ∈ Ioi 0 from mul_pos hp ht) (mul_le_mul_of_nonneg_left hst hp.le)
  rw [bform (mul_pos hp hs), bform (mul_pos hp ht),
    div_le_div_iff₀ (den_pos hp hs) (den_pos hp ht)] at h
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  apply nonpos_of_mul_nonpos_left _ hp
  linarith only [h]
end
end StarEndpoint
