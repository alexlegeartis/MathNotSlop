import Count
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open scoped BigOperators
open MeasureTheory
namespace SchneiderThree
abbrev R3 := Fin 3 → ℝ
abbrev BodyCoords (m : ℕ) := Fin m → R3
def diffBody (m : ℕ) (K : Set R3) : Set (BodyCoords m) :=
  {x | ∃ z ∈ K, ∀ i, z - x i ∈ K}
noncomputable def volR {E : Type*} [MeasureSpace E] (S : Set E) : ℝ :=
  (volume S).toReal

noncomputable def ratio (m : ℕ) (K : Set R3) : ℝ :=
  volR (diffBody m K) / volR K ^ m

theorem volume_assembly (m : ℕ) (hm : 2 ≤ m) (K : Set R3) (a b : ℝ)
    (hv : 0 < volR K)
    (coeff : (Fin (m+1) → ℕ) → ℝ)
    (poly_at_one : volR (diffBody m K) = ∑ d ∈ totalDeficits (Fin (m+1)), coeff d)
    (coeff1 : ∀ i, coeff (oneThree i) = volR K ^ m)
    (coeff2 : ∀ i k, i ≠ k → coeff (twoOne i k) = 3 * a * volR K ^ (m-1))
    (coeff3 : ∀ s : Finset (Fin (m+1)), s.card = 3 →
      coeff (allOne s) = b * volR K ^ (m-2)) :
    ratio m K = value m (a / volR K) (b / volR K ^ 2) := by
  let v := volR K
  have v0 : v ≠ 0 := ne_of_gt hv
  have h1 : v ^ m = v ^ (m-1) * v := by
    conv_lhs => rw [show m = m-1+1 by omega, pow_succ]
  have h2 : v ^ m = v ^ (m-2) * v^2 := by
    conv_lhs => rw [show m = m-2+2 by omega, pow_add]
  unfold ratio value
  rw [poly_at_one, sum_deficits coeff _ _ _ coeff1 coeff2 coeff3]
  simp only [Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
  change (((m:ℝ)+1) * v^m + (((m:ℝ)+1)*m) * (3*a*v^(m-1)) +
    (((m+1).choose 3 : ℕ) : ℝ) * (b*v^(m-2))) / v^m =
    (m:ℝ)+1+3*m*((m:ℝ)+1)*(a/v)+(((m+1).choose 3 : ℕ) : ℝ)*(b/v^2)
  rw [add_div, add_div, mul_div_assoc, div_self (pow_ne_zero _ v0), mul_one]
  rw [show (((m:ℝ)+1)*m)*(3*a*v^(m-1)) / v^m =
      3*m*((m:ℝ)+1)*(a/v) by
        rw [h1]; field_simp [v0, pow_ne_zero _ v0]]
  rw [show (((m+1).choose 3 : ℕ) : ℝ)*(b*v^(m-2)) / v^m =
      (((m+1).choose 3 : ℕ) : ℝ)*(b/v^2) by
        rw [h2]; field_simp [v0, pow_ne_zero _ v0]]

#print axioms volume_assembly
end SchneiderThree
