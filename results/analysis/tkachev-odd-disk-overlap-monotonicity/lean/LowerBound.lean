import TestPoly
open Set Topology
namespace Tk
noncomputable section
variable {a c S : ℝ} (A : Sol a c S)
include A
lemma pot_small {s : ℝ} (ha : a<1/40) (hc : c<10) (hs : s∈Icc 0 S) (hS : S≤7/6) :
    pot a c s<testC := by
  apply (div_lt_iff₀ (A.den_pos hs)).mpr
  have H := mul_le_mul (show a≤1/40 from ha.le)
    (pow_le_pow_left₀ hs.1 (hs.2.trans hS) 2) (sq_nonneg _) (by norm_num : (0:ℝ)≤1/40)
  unfold testC
  nlinarith
def refW (s : ℝ) : ℝ := s^3*(A.p s*testV s-A.v s*testP s)
lemma refW_deriv {s : ℝ} (h : s∈Ioo 0 S) :
    HasDerivAt (refW A) (-(s^2)*A.v s*(s*testQ s+3*testP s+s*pot a c s*testV s)) s := by
  have H := ((hasDerivAt_id s).pow 3).mul (((A.dp s).mul (test_dv s)).sub ((A.dv s).mul (test_dp s)))
  convert! H using 1 <;> try rfl
  simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,mul_one]
  linear_combination -(s^2*testV s)*(A.ode s h)
/-- The regular solution cannot vanish on [0,7/6] when a and c are in the stated range. -/
theorem first_lower (ha : a<1/40) (hc : c<10) : 7/6<S := by
  by_contra hn
  have hS : S≤7/6 := le_of_not_gt hn
  have cv : Continuous testV := continuous_iff_continuousAt.mpr fun s=>(test_dv s).continuousAt
  have cp : Continuous testP := continuous_iff_continuousAt.mpr fun s=>(test_dp s).continuousAt
  have H : StrictMonoOn (refW A) (Icc 0 S) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 S)
    · unfold refW
      exact ((continuous_id.pow 3).mul ((A.cp.mul cv).sub (A.cv.mul cp))).continuousOn
    · intro s hs
      rw [interior_Icc] at hs
      rw [(refW_deriv A hs).deriv]
      have hp := pot_small A ha hc (Ioo_subset_Icc_self hs) hS
      have hv := test_pos hs.1.le (hs.2.le.trans hS)
      have hr := test_residual_neg hs.1
      have hd : s*testQ s+3*testP s+s*pot a c s*testV s<0 := by
        have E := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hp hs.1) hv
        linarith
      have E := mul_pos (mul_pos (sq_pos_of_pos hs.1) (A.pos s hs)) (neg_pos.mpr hd)
      linarith
  have E := H (show (0:ℝ)∈Icc 0 S from ⟨le_rfl,A.hs.le⟩) ⟨A.hs.le,le_rfl⟩ A.hs
  have hr := A.p_neg A.hs le_rfl
  have ht := test_pos A.hs.le hS
  have Hn := mul_neg_of_pos_of_neg (pow_pos A.hs 3) (mul_neg_of_neg_of_pos hr ht)
  simp [refW,A.root] at E
  linarith
end
end Tk
