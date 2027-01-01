import Tail
open Finset
namespace Strauch
noncomputable section
def degrees {s : ℕ} (k : Fin s → ℕ) (J : Finset (Fin s)) (i : Fin s) : Finset ℕ :=
  if i ∈ J then {k i} else range (k i + 1)
def term {s : ℕ} (k : Fin s → ℕ) (J : Finset (Fin s)) (z : Fin s → ℝ)
    (i : Fin s) (d : ℕ) : ℝ :=
  (-z i)^d * (if i ∈ J then 1 else ((k i).choose d : ℝ))
lemma shift_choose {s : ℕ} (k : Fin s → ℕ) (J : Finset (Fin s)) (z : Fin s → ℝ)
    (i : Fin s) :
    (1 - (z i + if i ∈ J then 1 else 0))^k i =
      ∑ d ∈ degrees k J i, term k J z i d := by
  by_cases hi : i ∈ J
  · simp [degrees,term,hi]
  · simp only [degrees,term,hi,if_false,add_zero]
    rw [show 1-z i = -z i+1 by ring, add_pow]
    simp
lemma shifted_prod {s : ℕ} (k : Fin s → ℕ) (J : Finset (Fin s)) (z : Fin s → ℝ) :
    (∏ i, (1 - (z i + if i ∈ J then 1 else 0))^k i) =
    ∑ d ∈ Fintype.piFinset (degrees k J), ∏ i, term k J z i (d i) := by
  simp_rw [shift_choose k J z]
  exact Finset.prod_univ_sum (degrees k J) (term k J z)
end
end Strauch
