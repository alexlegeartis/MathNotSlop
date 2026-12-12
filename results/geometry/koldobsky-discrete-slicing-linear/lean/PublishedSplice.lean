import CompactSetup
import Mathlib.Data.Nat.Factorial.Basic

namespace KoldobskySplit

lemma moderate_root_bound {d : ℕ} (hd : 2 ≤ d) {M T : ℝ} (hM : 0 ≤ M)
    (hcap : M ≤ 4^d) (hroot : T^(d-1) = M^d) : T ≤ 16*M := by
  apply le_of_pow_le_pow_left₀ (n := d-1) (by omega) (by positivity)
  have he : (16 : ℝ)^(d-1) = 4^((d-1)*2) := by
    rw [Nat.mul_comm, pow_mul]; norm_num
  have hb : M ≤ 16^(d-1) :=
    hcap.trans (he ▸ pow_le_pow_right₀ (by norm_num) (by omega))
  rw [hroot, mul_pow]
  conv_lhs => rw [show d = (d-1)+1 by omega, pow_succ']
  exact mul_le_mul_of_nonneg_right hb (by positivity)

lemma moderate_count_bound {d : ℕ} (hd : 2 ≤ d) {c M T G H : ℝ}
    (hc : 0 < c) (hM : 0 ≤ M) (hT : 0 < T) (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hmass : 1 ≤ (d : ℝ) * M) (hcap : M ≤ 4^d) (hroot : T^(d-1) = M^d)
    (hRegev : min 1 (c / ((d : ℝ)*T)) * G ≤ H) :
    G ≤ max 9 (16/c) * d * M * H := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hC : (1 : ℝ) ≤ max 9 (16/c) := (by norm_num : (1:ℝ) ≤ 9).trans (le_max_left _ _)
  have hC0 := zero_le_one.trans hC
  rcases le_total (1 : ℝ) (c / ((d : ℝ)*T)) with h|h
  · rw [min_eq_left h, one_mul] at hRegev
    calc
      G ≤ H := hRegev
      _ = 1 * (1 * H) := by ring
      _ ≤ max 9 (16/c) * ((d : ℝ) * M * H) := by gcongr
      _ = _ := by ring
  · rw [min_eq_right h] at hRegev
    have hc' : c*G ≤ H * ((d : ℝ)*T) := by
      apply (div_le_iff₀ (mul_pos hd' hT)).mp
      simpa [div_mul_eq_mul_div] using hRegev
    have hc'' : G ≤ H * ((d : ℝ)*T) / c := (le_div_iff₀ hc).mpr (by rwa [mul_comm])
    calc
      G ≤ H * ((d : ℝ)*T) / c := hc''
      _ ≤ H * ((d : ℝ)*(16*M)) / c := by
        gcongr
        exact moderate_root_bound hd hM hcap hroot
      _ = (16/c) * d * M * H := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

lemma width_bound_from_power {d : ℕ} (hd : 2 ≤ d) {w M k : ℝ} (hM : 0 ≤ M)
    (hk : 0 ≤ k) (hk3 : k ≤ 3)
    (hFH : w^d ≤ (d.factorial : ℝ)*k^d*M^d) :
    w ≤ 3*d*M := by
  apply le_of_pow_le_pow_left₀ (by omega : d ≠ 0) (by positivity)
  have hf : (d.factorial : ℝ) ≤ (d : ℝ)^d := by exact_mod_cast Nat.factorial_le_pow d
  calc
    w^d ≤ (d.factorial : ℝ)*k^d*M^d := hFH
    _ ≤ (d : ℝ)^d * 3^d * M^d := by gcongr
    _ = (3*(d:ℝ)*M)^d := by simp only [mul_pow]; ring
#print axioms moderate_count_bound
#print axioms width_bound_from_power
end KoldobskySplit
