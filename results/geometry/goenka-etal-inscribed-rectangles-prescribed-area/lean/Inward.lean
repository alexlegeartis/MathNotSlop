import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
namespace PrescribedRectangle
/-- At g(v)=A/4 move to c•v. The radial BM bound gives the hypothesis
on G=g(c•v); no derivative at the boundary is needed. -/
lemma inward_improvement {A R L : ℝ} (hR : 0 < R) (h : R < A/2) (hl : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ G : ℝ, A/4*(2-c)^2 ≤ G →
      A/4 < G ∧ A/4 + R*Real.log L < G + R*Real.log (c*L) := by
  have ha : 0 < A := by linarith
  let c := (1 + 2*R/A)/2
  have hc : 0 < c := by unfold c; positivity
  have ht : c < 1 := by
    have := (div_lt_one ha).mpr (show 2*R < A by linarith)
    unfold c
    linarith
  have hr : R < A/2*c := by
    unfold c
    field_simp
    linarith
  refine ⟨c, hc, ht, ?_⟩
  intro G hG
  have g : A/4 + A/2*(1-c) ≤ G := by
    nlinarith [mul_nonneg ha.le (sq_nonneg (1-c))]
  have pos := mul_pos (half_pos ha) (sub_pos.mpr ht)
  have logb := Real.log_le_sub_one_of_pos (inv_pos.mpr hc)
  rw [Real.log_inv] at logb
  have loss : R*(c⁻¹-1) < A/2*(1-c) := by
    rw [show c⁻¹-1 = (1-c)/c by field_simp, ← mul_div_assoc]
    apply (div_lt_iff₀ hc).mpr
    nlinarith [mul_lt_mul_of_pos_right hr (sub_pos.mpr ht)]
  rw [Real.log_mul hc.ne' hl.ne']
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left logb hR.le]
end PrescribedRectangle
