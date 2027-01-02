import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic
namespace BrownComparison
open Finset
noncomputable def pgf {n : ℕ} (w : Finset (Fin n) → ℝ) (z : Fin n → ℂ) : ℂ :=
  ∑ S, (w S:ℂ) * ∏ i ∈ S, z i
/-- Borcea--Brändén--Liggett, Theorem 3.8(a)(b), exchangeable laws only.
The diagonal pgf is exactly the rank-sequence polynomial. -/
def ExchangeableSR : Prop :=
  ∀ (n : ℕ) (w : Finset (Fin n) → ℝ), (∀ S, 0 ≤ w S) →
    (∑ S,w S) = 1 → (∀ S T, S.card=T.card → w S=w T) →
    (∀ t : ℂ, pgf w (fun _=>t)=0 → t.im=0) →
      ∀ z, (∀ i, 0 < (z i).im) → pgf w z ≠ 0
noncomputable def unif : Finset (Fin 4) → ℝ := fun S => if S.card=2 then 1/6 else 0
lemma six : ((univ : Finset (Finset (Fin 4))).filter (fun S => S.card=2)).card=6 := by decide
lemma unif_mass : ∑ S, unif S = 1 := by
  unfold unif
  rw [← sum_filter,sum_const,nsmul_eq_mul,six]
  norm_num
lemma unif_diag (t : ℂ) : pgf unif (fun _ => t) = t^2 := by
  unfold pgf unif
  simp only [prod_const]
  have H (S : Finset (Fin 4)) : Complex.ofReal (if S.card=2 then (1/6:ℝ) else 0)*t^S.card =
      if S.card=2 then ((1/6:ℝ):ℂ)*t^S.card else 0 := by
    split_ifs <;> simp
  rw [sum_congr rfl (fun S _ => H S),← sum_filter]
  have E : (∑ S ∈ (univ : Finset (Finset (Fin 4))).filter (fun S=>S.card=2),
    ((1/6:ℝ):ℂ)*t^S.card) =
    ∑ S ∈ (univ : Finset (Finset (Fin 4))).filter (fun S=>S.card=2), ((1/6:ℝ):ℂ)*t^2 :=
    sum_congr rfl fun S h => by rw [(mem_filter.mp h).2]
  rw [E,sum_const,nsmul_eq_mul,six]
  push_cast
  ring
theorem uniform_basis_SR (E : ExchangeableSR) : ∀ z : Fin 4 → ℂ,
    (∀ i, 0 < (z i).im) → pgf unif z ≠ 0 := by
  apply E 4 unif (fun S => by unfold unif; split <;> norm_num) unif_mass
  · intro S T h
    simp [unif,h]
  · intro t h
    rw [unif_diag] at h
    have H : t=0 := by simpa using h
    simp [H]
end BrownComparison
