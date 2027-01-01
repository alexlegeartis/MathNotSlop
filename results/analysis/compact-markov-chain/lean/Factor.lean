import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
namespace CompactChain
variable {B R : Type} [Fintype B] [CommSemiring R] {n : ℕ}
theorem sum_words (f : Fin n → B → R) :
    (∑ x : Fin n → B, ∏ i, f i (x i)) = ∏ i, ∑ b, f i b :=
  (Fintype.prod_sum (κ := fun _ => B) f).symm

theorem sum_snoc (f : (Fin (n+1) → B) → R) :
    (∑ x, f x) = ∑ b : B, ∑ x : Fin n → B, f (Fin.snoc x b) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => B)) f, Fintype.sum_prod_type]
  rfl
end CompactChain
