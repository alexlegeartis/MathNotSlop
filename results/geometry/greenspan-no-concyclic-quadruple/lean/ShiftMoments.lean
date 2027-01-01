import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
namespace Greenspan
theorem shifted_vandermonde {K : Type*} [Field K] {n : ℕ} {z c : Fin n → K}
    (hi : Function.Injective z) (hz : ∀ i, z i ≠ 0)
    (hm : ∑ j, c j / z j = 0)
    (hp : ∀ k : ℕ, k+1 < n → (∑ j, c j * z j ^ k) = 0) : c = 0 := by
  have h : (fun i => c i / z i) = (0 : Fin n → K) := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
    rintro ⟨k,hk⟩
    cases k with
    | zero =>
      change (∑ j, c j / z j * z j ^ (0 : ℕ)) = 0
      simpa using hm
    | succ k =>
      change (∑ j, c j / z j * z j ^ (k+1)) = 0
      rw [← hp k hk]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ]
      have hne := hz j
      field_simp
  funext i
  have he : c i / z i = 0 := congrFun h i
  exact (div_eq_zero_iff.mp he).resolve_right (hz i)
end Greenspan
