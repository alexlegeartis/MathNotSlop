import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
open Finset Filter Topology
namespace Sofi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Weak consequence of cotype two, using maximum instead of mean square. -/
def SignTwo (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (f : Fin d → E),
    ∃ σ : Fin d → ℝ, (∀ i, |σ i| = 1) ∧
      ∑ i, ‖f i‖^2 ≤ C * ‖∑ i, σ i • f i‖^2
lemma no_sign_two (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (f : ∀ n, Fin (d n) → E) (hf : ∀ n i, ‖f n i‖ = 1)
    (h : ∀ n (σ : Fin (d n) → ℝ), (∀ i, |σ i|=1) →
      (2:ℝ)^n * ‖∑ i, σ i • f n i‖^2 ≤ d n) : ¬ SignTwo E := by
  rintro ⟨C,hC,bound⟩
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_gt_atTop C)).exists
  obtain ⟨σ,hs,H⟩ := bound (d n) (f n)
  simp only [hf,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at H
  have hp : (0:ℝ) < d n := by exact_mod_cast hd n
  have hc := mul_le_mul_of_nonneg_left (h n σ hs) hC.le
  have hu := mul_le_mul_of_nonneg_left H (show (0:ℝ) ≤ 2^n by positivity)
  change C < (2:ℝ)^n at hn
  nlinarith only [hc,hu,mul_lt_mul_of_pos_right hn hp]
end Sofi
