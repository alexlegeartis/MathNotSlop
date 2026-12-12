import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DynamicalLang

/-- Northcott supplies the finite set of attained small positive heights. -/
theorem remove_additive {ι : Type*} (H M : ι → ℝ) (C : ℝ) (hC : 0 < C)
    (positive : ∀ i, 0 < H i) (bound : ∀ i, M i ≤ C*(1+H i))
    (small : Set.Finite {t : ℝ | ∃ i, t = H i ∧ H i ≤ 1}) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c*M i ≤ H i := by
  classical
  let S := insert 1 small.toFinset
  have Sne : S.Nonempty := Finset.insert_nonempty _ _
  let ε := S.min' Sne
  have hεS : ε ∈ S := Finset.min'_mem _ _
  have εpos : 0 < ε := by
    rcases (Finset.mem_insert.mp hεS) with he | hs
    · rw [he]; norm_num
    · obtain ⟨i,hi,-⟩ := (small.mem_toFinset).mp hs
      rw [hi]
      exact positive i
  have ε1 : ε ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have εH (i : ι) : ε ≤ H i := by
    by_cases h : H i ≤ 1
    · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
        ((small.mem_toFinset).mpr ⟨i,rfl,h⟩))
    · exact ε1.trans (le_of_not_ge h)
  let c := ε/(2*C)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,fun i => (mul_le_mul_of_nonneg_left (bound i) hc.le).trans ?_⟩
  have h₁ := εH i
  have h₂ := mul_le_mul_of_nonneg_right ε1 (positive i).le
  have cancel : c*C = ε/2 := by dsimp [c]; field_simp
  rw [← mul_assoc, cancel]
  nlinarith only [h₁,h₂]

theorem scalar_combine
    {ι : Type*} (H j Δ d moduli dyn : ι → ℝ)
    (a e C₁ C₂ b : ℝ) (ha : 0 < a) (he : 0 < e)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hb : 0 ≤ b) (D : ℝ) (hD : 0 ≤ D)
    (hH : ∀ i, 0 < H i)
    (hfaith : ∀ i, e*j i ≤ moduli i+C₁)
    (hLang : ∀ i, a*moduli i-b ≤ dyn i)
    (hheight : ∀ i, dyn i = 2*H i)
    (htwist : ∀ i, d i ≤ C₂*(1+j i+H i))
    (hdegree : ∀ i, Δ i ≤ D*d i)
    (small : Set.Finite {t : ℝ | ∃ i, t = H i ∧ H i ≤ 1}) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c*max 1 (max (j i) (Δ i)) ≤ H i := by
  let B := (2+b+a*C₁)/(a*e)
  have hB : 0 < B := by dsimp [B]; positivity
  let C := 1+B+D*C₂*(1+B)
  have hC : 0 < C := by dsimp [C]; positivity
  refine remove_additive H (fun i => max 1 (max (j i) (Δ i))) C hC hH ?_ small
  intro i
  have hi := hH i
  have hj : j i ≤ B*(1+H i) := by
    calc
      j i ≤ (2*H i+b+a*C₁)/(a*e) := by
        apply (le_div_iff₀ (mul_pos ha he)).mpr
        have h := mul_le_mul_of_nonneg_left (hfaith i) ha.le
        have hk := hLang i
        rw [hheight] at hk
        nlinarith only [h,hk]
      _ ≤ B*(1+H i) := by
        dsimp [B]
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ (mul_pos ha he).le
        have h := mul_nonneg (add_nonneg hb (mul_nonneg ha.le hC₁)) hi.le
        nlinarith only [h]
  have hdel : Δ i ≤ D*C₂*(1+B)*(1+H i) := by
    calc
      Δ i ≤ D*d i := hdegree i
      _ ≤ D*(C₂*(1+j i+H i)) := mul_le_mul_of_nonneg_left (htwist i) hD
      _ ≤ D*C₂*(1+B)*(1+H i) := by
        have h := mul_le_mul_of_nonneg_left hj (mul_nonneg hD hC₂)
        linarith only [h]
  have hBp : 0 ≤ 1 + B := by linarith only [hB]
  apply max_le
  · have h := mul_nonneg (add_nonneg hB.le (mul_nonneg (mul_nonneg hD hC₂) hBp)) (by linarith : 0 ≤ 1 + H i)
    dsimp [C]
    nlinarith only [h,hi]
  · apply max_le
    · dsimp [C]
      have h := mul_nonneg (add_nonneg zero_le_one (mul_nonneg (mul_nonneg hD hC₂) hBp)) (by linarith : 0 ≤ 1 + H i)
      nlinarith only [h,hj]
    · dsimp [C]
      have h := mul_nonneg (add_nonneg zero_le_one hB.le) (by linarith : 0 ≤ 1 + H i)
      nlinarith only [h,hdel]

#print axioms remove_additive
#print axioms scalar_combine
end DynamicalLang
