import Ball
import Split
open Set MeasureTheory Real
namespace QHyp
theorem same_side {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    k deltaB a b = log ((1-a)/(1-b)) := by
  have h0 := ha.trans hab
  have pa : 0 < deltaB a := by rw [deltaB,Real.norm_eq_abs,abs_of_nonneg ha]; linarith
  have pb : 0 < deltaB b := by rw [deltaB,Real.norm_eq_abs,abs_of_nonneg h0]; linarith
  have eq : 1 + (b-a)/(1-b) = (1-a)/(1-b) := by
    have : 0 < 1-b := by linarith
    field_simp; ring
  apply le_antisymm
  · let p : Path deltaB b a :=
      { T := b-a, γ := fun s => b-s, hT := sub_nonneg.mpr hab
        start := sub_zero b
        finish := by ring
        lip := by
          apply LipschitzOnWith.of_dist_le_mul
          intro s _ t _
          simp only [NNReal.coe_one,one_mul,Real.dist_eq,show b-s-(b-t)=t-s by ring,abs_sub_comm t s]; exact
            (show |s-t| ≤ |s-t| from le_rfl)
        inside := by
          rintro s ⟨l,u⟩
          rw [deltaB,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ b-s by linarith)]
          linarith }
    rw [k_symm (ball_path pa pb),← eq,← inv_integral_add (by linarith : 0 < 1-b) (sub_nonneg.mpr hab)]
    apply (k_le p).trans
    apply le_of_eq
    change (∫ s in 0..b-a, (deltaB (b-s))⁻¹) = _
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (sub_nonneg.mpr hab)]
    rintro s ⟨l,u⟩
    change (1-‖b-s‖)⁻¹=(1-b+s)⁻¹
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ b-s by linarith),show 1-(b-s)=1-b+s by ring]
  · apply le_trans _ (ball_lower pa pb)
    unfold jB deltaB
    rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg h0,
      abs_of_nonpos (sub_nonpos.mpr hab),neg_sub,min_eq_right (by linarith),eq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma refl_le {x y : E} (p : Path deltaB x y) : k deltaB (-x) (-y) ≤ k deltaB x y := by
  apply le_k p
  intro q
  let u : Path deltaB (-x) (-y) :=
    { T := q.T, γ := fun t => -q.γ t, hT := q.hT
      start := by simp [q.start]
      finish := by simp [q.finish]
      lip := by
        apply LipschitzOnWith.of_dist_le_mul
        intro a ha b hb
        simpa using q.lip.dist_le_mul a ha b hb
      inside := by intro s hs; simpa [deltaB] using q.inside s hs }
  exact (k_le u).trans (le_of_eq (by simp [cost,u,deltaB]))
theorem reflect_k {x y : E} (hx : 0 < deltaB x) (hy : 0 < deltaB y) :
    k deltaB (-x) (-y) = k deltaB x y := by
  refine le_antisymm (refl_le (ball_path hx hy)) ?_
  simpa using refl_le (ball_path (x := -x) (y := -y) (by simpa [deltaB] using hx)
    (by simpa [deltaB] using hy))
end QHyp
