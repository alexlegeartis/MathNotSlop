import Cotype
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset
lemma finite_mean_witness {ι : Type*} [Fintype ι] [Nonempty ι] (g : ι → ℝ) :
    ∃ i, (∑ j, g j) / (Fintype.card ι : ℝ) ≤ g i := by
  classical
  obtain ⟨i,_,h⟩ := exists_max_image univ g univ_nonempty
  refine ⟨i, (div_le_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos))).mpr ?_⟩
  calc
    _ ≤ ∑ _j : ι, g i := sum_le_sum h
    _ = _ := by simp [mul_comm]
-- Append after finite_mean_witness with Cotype imported
namespace Sofi
lemma signTwo_from_mean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : ℝ) (hc : 0 < C)
    (h : ∀ (d : ℕ) (f : Fin d → E),
      ∑ i, ‖f i‖^2 ≤ C * ((∑ σ : Fin d → Bool, ‖∑ i, (if σ i then (1:ℝ) else -1) • f i‖^2) /
        (Fintype.card (Fin d → Bool) : ℝ))) : SignTwo E := by
  refine ⟨C,hc,?_⟩
  intro d f
  obtain ⟨σ,hh⟩ := finite_mean_witness (fun σ : Fin d → Bool =>
    ‖∑ i, (if σ i then (1:ℝ) else -1) • f i‖^2)
  refine ⟨fun i => if σ i then 1 else -1, ?_, (h d f).trans (mul_le_mul_of_nonneg_left hh hc.le)⟩
  intro i
  cases hσ : σ i <;> simp [hσ]
end Sofi
