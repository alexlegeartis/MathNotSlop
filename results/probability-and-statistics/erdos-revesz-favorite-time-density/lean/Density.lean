import Enumeration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
open MeasureTheory Filter Topology Real
namespace ER
def rateAt (f : Path) (d : ℝ) := ∀ᶠ n : ℕ in atTop,
    (kappa f n:ℝ) ≤ (2:ℝ)^(1/2+d)*(n:ℝ)^(1/2+d)
lemma density (f : Path) (h : rateAt f (1/4)) :
    Tendsto (fun n => (kappa f n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have H : Tendsto (fun n : ℕ => (2:ℝ)^((1:ℝ)/2+1/4)*(n:ℝ)^(-(1/4:ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp
      tendsto_natCast_atTop_atTop).const_mul ((2:ℝ)^((1:ℝ)/2+1/4))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · exact Eventually.of_forall fun n => by positivity
  · unfold rateAt at h
    filter_upwards [h,eventually_gt_atTop 0] with n hn np
    have r : 0 < (n:ℝ) := by exact_mod_cast np
    apply (div_le_div_of_nonneg_right hn r.le).trans
    rw [mul_div_assoc,show -(1/4:ℝ) = 1/2+1/4-1 by norm_num,Real.rpow_sub r,Real.rpow_one]
lemma all_rates {μ : Measure Path} (h : ∀ d : ℝ, 0 < d → ∀ᵐ f ∂μ, rateAt f d) :
    ∀ᵐ f ∂μ, ∀ d : ℝ, 0 < d → rateAt f d := by
  have R : ∀ᵐ f ∂μ, ∀ m : ℕ, rateAt f (1/((m:ℝ)+1)) :=
    ae_all_iff.mpr fun m => h _ (by positivity)
  filter_upwards [R] with f hf
  intro d hd
  obtain ⟨m,hm⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)).exists
  have he : 1/((m:ℝ)+1) < d := hm
  unfold rateAt at *
  filter_upwards [hf m,eventually_ge_atTop 1] with n hn hn'
  have r : (1:ℝ) ≤ n := by exact_mod_cast hn'
  apply hn.trans
  exact mul_le_mul (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    (rpow_le_rpow_of_exponent_le r (by linarith)) (by positivity) (by positivity)
lemma full_density {μ : Measure Path} (h : ∀ d : ℝ, 0 < d → ∀ᵐ f ∂μ, rateAt f d)
    (hi : ∀ᵐ f ∂μ, ∀ n : ℕ, ∃ t > n, tie f (t+1)) :
    ∀ᵐ f ∂μ, (∀ d : ℝ, 0 < d → rateAt f d) ∧
      Tendsto (fun n => (kappa f n:ℝ)/(n:ℝ)) atTop (𝓝 0) ∧
      ∃ ν : ℕ → ℕ, StrictMono ν ∧ ν 0 = 0 ∧ (∀ j, kappa f (ν j) = j) ∧
        (∀ j > 0, tie f (ν j+1)) ∧
        Tendsto (fun j => (ν j:ℝ)/(j:ℝ)) atTop atTop := by
  filter_upwards [all_rates h,hi] with f hf hi'
  have z := density f (hf _ (by norm_num))
  exact ⟨hf,z,enumeration f hi' z⟩
end ER
