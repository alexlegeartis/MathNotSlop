import Basic
open Finset
namespace CarlsonBox
variable {k N : ℕ}
def point (x : Fin k → Fin (N+1)) : Fin (k+1) → ℤ :=
  Fin.cons (-(∑ i, ((x i).val : ℤ))) (fun i => ((x i).val : ℤ))
lemma inj : Function.Injective (point (k:=k) (N:=N)) := by
  intro x y h
  funext i
  apply Fin.ext
  have he := congrFun h i.succ
  simpa [point] using he
lemma zero (x : Fin k → Fin (N+1)) : ∑ i, point x i = 0 := by
  simp [Fin.sum_univ_succ,point]
lemma bound (x : Fin k → Fin (N+1)) (i : Fin (k+1)) :
    |point x i| ≤ (k:ℤ)*N := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [point, Fin.cons_zero, abs_neg]
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ ∑ _i : Fin k, (N:ℤ) := sum_le_sum fun j _ => by exact_mod_cast (Nat.le_of_lt_succ (x j).isLt)
      _ = _ := by simp
  · simp only [point, Fin.cons_succ]
    rw [abs_of_nonneg (by positivity)]
    have hk : (1:ℤ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := j.isLt; omega)
    have hj : ((x j).val:ℤ) ≤ N := by exact_mod_cast (Nat.le_of_lt_succ (x j).isLt)
    exact hj.trans (le_mul_of_one_le_left (by positivity) hk)
lemma size : (univ.image (point (k:=k) (N:=N))).card = (N+1)^k := by
  rw [card_image_of_injective _ inj, card_univ]
  simp [Fintype.card_fun]
end CarlsonBox
