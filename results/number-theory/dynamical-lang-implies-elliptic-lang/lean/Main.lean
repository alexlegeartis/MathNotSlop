import LocalPoint

namespace DynamicalLang

/-- Each member may be defined over a different number field. The model
witness lies in the common algebraic closure, and its canonical height
is a function of its short model and its x-coordinate. -/
theorem lang_from_point_models {ι F : Type*}
    (H J normalizedDisc logNorm moduli dynamic : ι → ℝ)
    (degree : F → ℕ) (D : ℕ) (height : F → ℝ)
    (read : F × F × F → ℝ)
    (a e C C₁ b : ℝ) (ha : 0 < a) (he : 0 < e)
    (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hb : 0 ≤ b)
    (pos : ∀ i, 0 < H i) (jpos : ∀ i, 0 ≤ J i)
    (proj : ∀ i, e*J i ≤ moduli i+C₁)
    (dynamicalLang : ∀ i, a*moduli i-b ≤ dynamic i)
    (conjugacy : ∀ i, dynamic i = 2*H i)
    (normalization : ∀ i, logNorm i ≤ D*normalizedDisc i)
    (northcott : ∀ T : ℝ, {z : F | degree z ≤ D ∧ height z ≤ T}.Finite)
    (models : ∀ i, let M := (6+5*C)*(1+J i+H i)
      ∃ (A B X : F), degree A ≤ D ∧ degree B ≤ D ∧ degree X ≤ D ∧
        height A ≤ 12*M ∧ height B ≤ 12*M ∧ height X ≤ 2*H i+C*(1+24*M)/3 ∧
        H i = read (A,B,X) ∧ normalizedDisc i ≤ C+348*M) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c*max 1 (max (J i) (logNorm i)) ≤ H i := by
  let B₀ := (2+b+a*C₁)/(a*e)
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have jbound (i : ι) : J i ≤ B₀*(1+H i) := by
    calc
      J i ≤ (2*H i+b+a*C₁)/(a*e) := by
        apply (le_div_iff₀ (mul_pos ha he)).mpr
        have h := mul_le_mul_of_nonneg_left (proj i) ha.le
        have hk := dynamicalLang i
        rw [conjugacy] at hk
        nlinarith only [h,hk]
      _ ≤ B₀*(1+H i) := by
        dsimp [B₀]
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ (mul_pos ha he).le
        have h := mul_nonneg (add_nonneg hb (mul_nonneg ha.le hC₁)) (pos i).le
        nlinarith only [h]
  let M₀ := (6+5*C)*(2+2*B₀)
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  let T := 12*M₀ + 2 + C*(1+24*M₀)/3
  let S : Set F := {z | degree z ≤ D ∧ height z ≤ T}
  have small := finite_small_heights H read S (northcott T) (by
    intro i hi
    obtain ⟨A,B,X,dA,dB,dX,hA,hB,hX,hread,_⟩ := models i
    have hj : J i ≤ 2*B₀ := by
      exact (jbound i).trans (by nlinarith only [mul_le_mul_of_nonneg_left hi hB₀])
    have hm : (6+5*C)*(1+J i+H i) ≤ M₀ := by
      exact mul_le_mul_of_nonneg_left (by linarith only [hj,hi]) (by positivity)
    have H₀ : 0 ≤ C*(1+24*M₀)/3 := by positivity
    have hh := mul_le_mul_of_nonneg_left hm hC
    refine ⟨A,B,X,⟨dA,?_⟩,⟨dB,?_⟩,⟨dX,?_⟩,hread⟩
    · dsimp [T]; linarith only [hA,hm,H₀]
    · dsimp [T]; linarith only [hB,hm,H₀]
    · dsimp [T]; linarith only [hX,hi,hh,hM₀])
  let D₀ := C+348*(6+5*C)
  have hd0 : 0 ≤ D₀ := by dsimp [D₀]; positivity
  refine scalar_combine H J logNorm normalizedDisc moduli dynamic a e C₁ D₀ b
    ha he hC₁ hd0 hb D (by positivity) pos proj dynamicalLang conjugacy ?_ normalization small
  intro i
  obtain ⟨A,B,X,_,_,_,_,_,_,_,hδ⟩ := models i
  dsimp [D₀]
  have h := mul_nonneg hC (add_nonneg (jpos i) (pos i).le)
  linarith only [hδ,h]

#print axioms lang_from_point_models
end DynamicalLang
