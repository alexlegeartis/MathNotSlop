import Base
import Mathlib.Tactic.Abel
open Finset
namespace Sofi
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
lemma signUpper {ι : Type*} (f : ι → H) (s : Finset ι) :
    ∃ σ : ι → ℝ, (∀ i, |σ i| = 1) ∧ ‖∑ i ∈ s, σ i • f i‖^2 ≤ ∑ i ∈ s, ‖f i‖^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨σ,hs,h⟩ := ih
    let y := ∑ j ∈ s, σ j • f j
    have pair := parallelogram_law_with_norm ℝ (f i) y
    have step : ∃ a : ℝ, |a| = 1 ∧ ‖a • f i + y‖^2 ≤ ‖f i‖^2 + ‖y‖^2 := by
      by_cases hp : ‖f i + y‖^2 ≤ ‖f i‖^2 + ‖y‖^2
      · exact ⟨1,abs_one,by simpa using hp⟩
      · refine ⟨-1,by simp,?_⟩
        rw [neg_smul,one_smul,show -f i + y = -(f i - y) by abel,norm_neg]
        nlinarith
    obtain ⟨a,ha,hstep⟩ := step
    refine ⟨fun j => if j=i then a else σ j,fun j => by dsimp only; split <;> simp [ha,hs],?_⟩
    have he : ∑ j ∈ s, (if j=i then a else σ j) • f j = y := by
      apply sum_congr rfl
      intro j hj
      rw [if_neg (show j ≠ i by rintro rfl; contradiction)]
    rw [sum_insert hi,sum_insert hi]
    dsimp only
    rw [if_pos rfl,he]
    exact hstep.trans (add_le_add le_rfl h)
end Sofi
-- Append after signUpper. 
namespace Sofi
open Finset
lemma no_hilbert {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (f : ∀ n, Fin (d n) → E) (hf : ∀ n i, ‖f n i‖ = 1)
    (h : ∀ n (σ : Fin (d n) → ℝ), (∀ i, |σ i|=1) →
      (2:ℝ)^n * (d n : ℝ) ≤ ‖∑ i, σ i • f n i‖^2)
    (T : E →L[ℝ] H) (K : ℝ) (hl : ∀ x, ‖x‖ ≤ K * ‖T x‖) : False := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (K^2*‖T‖^2) (by norm_num : (1:ℝ)<2)
  obtain ⟨σ,hs,hu⟩ := signUpper (fun j => T (f n j)) univ
  let x := ∑ j, σ j • f n j
  have he : ∑ j, σ j • T (f n j) = T x := by simp [x,map_sum]
  rw [he] at hu
  have ht : ‖T x‖^2 ≤ (d n : ℝ) * ‖T‖^2 := by
    refine hu.trans ?_
    calc
      _ ≤ ∑ _j : Fin (d n), ‖T‖^2 := by
        apply sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [hf] using T.le_opNorm (f n i)) 2
      _ = _ := by simp
  have hp : (0:ℝ) < d n := by exact_mod_cast hd n
  apply (not_le_of_gt (mul_lt_mul_of_pos_right hn hp))
  calc
    _ ≤ ‖x‖^2 := h n σ hs
    _ ≤ (K * ‖T x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (hl x) 2
    _ = K^2 * ‖T x‖^2 := mul_pow _ _ _
    _ ≤ K^2 * ((d n : ℝ) * ‖T‖^2) := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    _ = _ := by ring
end Sofi
