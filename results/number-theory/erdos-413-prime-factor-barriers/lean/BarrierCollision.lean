import BarrierVectorCount
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped BigOperators
namespace OSP.Erdos413

open scoped Classical in
theorem pinned_two_mass {I P : Type*} [Fintype I] [Fintype P]
    (w : P → ℝ) (hw : ∑ p, w p = 1) (i j : I) (hij : i ≠ j) (p : P) :
    (∑ a : I → P, if a i = p ∧ a j = p then ∏ k, w (a k) else 0) = w p ^ 2 := by
  classical
  let t (k : I) : Finset P := if k = i ∨ k = j then {p} else Finset.univ
  have he (a : I → P) : a ∈ Fintype.piFinset t ↔ a i = p ∧ a j = p := by
    rw [Fintype.mem_piFinset]
    constructor
    · exact fun h => ⟨by simpa [t] using h i, by simpa [t] using h j⟩
    · rintro ⟨hi,hj⟩ k
      by_cases hk : k = i ∨ k = j
      · rcases hk with rfl | rfl <;> simp [t, hi, hj]
      · simp [t, hk]
  calc
    _ = ∑ a ∈ Fintype.piFinset t, ∏ k, w (a k) := by
      rw [← Finset.sum_filter]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, he]
    _ = ∏ k, ∑ q ∈ t k, w q := (Finset.prod_univ_sum t (fun _ q => w q)).symm
    _ = ∏ k ∈ ({i,j} : Finset I), w p := by
      have hh (k : I) : (∑ q ∈ t k, w q) = if k ∈ ({i,j} : Finset I) then w p else 1 := by
        by_cases hk : k = i ∨ k = j <;> simp [t, hk, hw]
      simp_rw [hh]
      rw [← Finset.prod_filter]
      congr 1
      ext k
      simp
    _ = _ := by simp [hij, pow_two]

#print axioms pinned_two_mass
end OSP.Erdos413
