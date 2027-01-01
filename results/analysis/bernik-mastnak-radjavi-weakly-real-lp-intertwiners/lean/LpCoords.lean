import CoordsBase
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Complex.Basic

namespace BMR
open MeasureTheory Complex
open scoped ENNReal
noncomputable section
variable {α : Type*} [MeasurableSpace α]

def lpCoords (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α) :
    RealCoords (Lp ℂ p μ) (Lp ℝ p μ) := by
  let R := Complex.reCLM.compLpL p μ
  let J := Complex.imCLM.compLpL p μ
  let C := Complex.ofRealCLM.compLpL p μ
  let A := R.prod J
  let B : (Lp ℝ p μ × Lp ℝ p μ) →L[ℝ] Lp ℂ p μ :=
    C.coprod (Complex.I • C)
  have hr (z : Lp ℂ p μ) : ∀ᵐ a ∂μ, R z a = (z a).re :=
    Complex.reCLM.coeFn_compLpL z
  have hj (z : Lp ℂ p μ) : ∀ᵐ a ∂μ, J z a = (z a).im :=
    Complex.imCLM.coeFn_compLpL z
  have hc (x : Lp ℝ p μ) : ∀ᵐ a ∂μ, C x a = (x a : ℂ) :=
    Complex.ofRealCLM.coeFn_compLpL x
  have hb (x y : Lp ℝ p μ) : ∀ᵐ a ∂μ, B (x,y) a = (x a : ℂ) + I * (y a : ℂ) := by
    change ∀ᵐ a ∂μ, (C x + I • C y : Lp ℂ p μ) a = _
    filter_upwards [Lp.coeFn_add (C x) (I • C y), Lp.coeFn_smul I (C y), hc x, hc y]
      with a ha hs hx hy
    simp only [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hx, hy]
  have hl : Function.LeftInverse B A := by
    intro z
    apply Lp.ext
    filter_upwards [hb (R z) (J z), hr z, hj z] with a ha h1 h2
    change B (R z,J z) a = z a
    rw [ha,h1,h2,mul_comm I,Complex.re_add_im]
  have hi : Function.RightInverse B A := by
    rintro ⟨x,y⟩
    apply Prod.ext
    · change R (B (x,y)) = x
      apply Lp.ext
      filter_upwards [hr (B (x,y)), hb x y] with a ha h
      simp [ha,h]
    · change J (B (x,y)) = y
      apply Lp.ext
      filter_upwards [hj (B (x,y)), hb x y] with a ha h
      simp [ha,h]
  refine ⟨ContinuousLinearEquiv.equivOfInverse A B hl hi, ?_⟩
  intro z
  change (R (I • z), J (I • z)) = (-J z, R z)
  apply Prod.ext
  · change R (I • z) = -J z
    apply Lp.ext
    filter_upwards [hr (I • z), Lp.coeFn_smul I z, Lp.coeFn_neg (J z), hj z]
      with a ha hs hn hj'
    change R (I • z) a = (-J z) a
    rw [ha,hs,hn]
    simp [hj',smul_eq_mul]
  · change J (I • z) = R z
    apply Lp.ext
    filter_upwards [hj (I • z), Lp.coeFn_smul I z, hr z] with a ha hs hr'
    simp [ha,hs,hr',smul_eq_mul]
#print axioms lpCoords
end
end BMR
