import MomentEuler
import Mathlib.Analysis.SpecificLimits.Normed

open scoped BigOperators
namespace ErdosMultiplicity

theorem finite_geometric_first_moment_half (M : ℕ) :
    (∑ t∈Finset.range M, ((t:ℝ)+1)*(1/2:ℝ)^t) ≤ 4 := by
  let g (t : ℕ) := ((t:ℝ)+1)*(1/2:ℝ)^t
  have H := hasSum_choose_mul_geometric_of_norm_lt_one' (R:=ℝ) 1 (r:=(1/2:ℝ)) (by norm_num)
  have h4 : Ring.inverse (1-(1/2:ℝ))^(1+1:ℕ)=4 := by norm_num [Ring.inverse_eq_inv]
  rw [h4] at H
  have hg : HasSum g 4 := by simpa [g] using H
  rw [←hg.tsum_eq]
  exact hg.summable.sum_le_tsum (Finset.range M) (by intro i hi; positivity)

theorem conditional_local_tail_le (M b : ℕ) (p : ℝ) (hp : 2≤p) (hb : 1≤b) :
    (∑ t∈Finset.range M, (2*((b:ℝ)+(t:ℝ)+1)-1)/p^(t+1)) ≤ 4*(2*(b:ℝ)+1)/p := by
  have hp0 : 0<p := by linarith
  have H := finite_geometric_first_moment_half M
  calc
    _ ≤ ∑ t∈Finset.range M, ((2*(b:ℝ)+1)/p)*(((t:ℝ)+1)*(1/2:ℝ)^t) := by
      apply Finset.sum_le_sum
      intro t ht
      have hb' : (1:ℝ)≤b := by exact_mod_cast hb
      have ht' : (0:ℝ)≤t := by positivity
      have hN : 2*((b:ℝ)+(t:ℝ)+1)-1 ≤ (2*(b:ℝ)+1)*((t:ℝ)+1) := by nlinarith
      rw [pow_succ,←div_div]
      calc
        _ ≤ ((2*(b:ℝ)+1)*((t:ℝ)+1))/p^t/p :=
           div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hN (by positivity)) hp0.le
        _ ≤ ((2*(b:ℝ)+1)*((t:ℝ)+1))/(2:ℝ)^t/p := by
           apply div_le_div_of_nonneg_right _ hp0.le
           exact div_le_div_of_nonneg_left (by positivity) (by positivity)
             (pow_le_pow_left₀ (by norm_num) hp t)
        _ = _ := by
           simp only [div_pow,one_pow]
           ring
    _ = ((2*(b:ℝ)+1)/p)*(∑ t∈Finset.range M, ((t:ℝ)+1)*(1/2:ℝ)^t) := by rw [Finset.mul_sum]
    _ ≤ ((2*(b:ℝ)+1)/p)*4 := mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by ring

theorem unrestricted_local_tail_le (M : ℕ) (p : ℝ) (hp : 2≤p) :
    (∑ t∈Finset.range M, (2*((t:ℝ)+2)-1)/p^(t+2)) ≤ 12/p^2 := by
  have hp0 : (0:ℝ)<p := by linarith
  have H := finite_geometric_first_moment_half M
  calc
    _ ≤ ∑ t∈Finset.range M, (3/p^2)*(((t:ℝ)+1)*(1/2:ℝ)^t) := by
      apply Finset.sum_le_sum
      intro t ht
      have ht' : (0:ℝ)≤t := by positivity
      have hN : 2*((t:ℝ)+2)-1 ≤ 3*((t:ℝ)+1) := by linarith
      rw [pow_add,←div_div]
      calc
        _ ≤ (3*((t:ℝ)+1))/p^t/p^2 :=
           div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hN (by positivity)) (by positivity)
        _ ≤ (3*((t:ℝ)+1))/(2:ℝ)^t/p^2 := by
           apply div_le_div_of_nonneg_right _ (by positivity)
           exact div_le_div_of_nonneg_left (by positivity) (by positivity)
             (pow_le_pow_left₀ (by norm_num) hp t)
        _ = _ := by
           simp only [div_pow,one_pow]
           ring
    _ = (3/p^2)*(∑ t∈Finset.range M, ((t:ℝ)+1)*(1/2:ℝ)^t) := by rw [Finset.mul_sum]
    _ ≤ (3/p^2)*4 := mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by ring

#print axioms conditional_local_tail_le
#print axioms unrestricted_local_tail_le
end ErdosMultiplicity
