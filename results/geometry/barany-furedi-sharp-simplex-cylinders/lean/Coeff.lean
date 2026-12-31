import Core
open Finset Set
noncomputable section
namespace BF

theorem A_nonneg {n k : ℕ} (hk : k≤n) : 0≤A n k := by
  unfold A; exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) (by positivity)

theorem A_zero_right (n : ℕ) (hn : 0 < n) : A n 0=1 := by
  have hnr : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  simp [A,hnr]

theorem A_diag (n : ℕ) : A n n=0 := by simp [A]

theorem A_lt_one {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : k≤n) : A n k<1 := by
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn
  have hkr : 0<(k:ℝ) := by exact_mod_cast hk
  unfold A; apply (div_lt_iff₀ (by positivity)).2
  nlinarith

theorem A_pos {n k : ℕ} (hk : k < n) : 0<A n k := by
  have hnr : 0<(n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold A; exact div_pos (sub_pos.mpr (by exact_mod_cast hk)) (by positivity)

theorem A_mono {m n k : ℕ} (hm : 0 < m) (hmn : m≤n) (hk : k≤m) : A m k≤A n k := by
  have hmr : 0<(m:ℝ) := by exact_mod_cast hm
  have hnr : 0<(n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hkn : (m:ℝ)≤n := by exact_mod_cast hmn
  unfold A
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_nonneg (show 0≤(k:ℝ)*((k:ℝ)+1) by positivity) (sub_nonneg.mpr hkn)]

theorem A_step {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    A (n-1) k + (1-A (n-1) k)/(n:ℝ)^2 = A n k := by
  have hn : 1<n := by omega
  have hnr : 1<(n:ℝ) := by exact_mod_cast hn
  unfold A
  rw [Nat.cast_sub (show 1≤n by omega),Nat.cast_one]
  field_simp [show (n:ℝ)≠0 by linarith,show ((n:ℝ)-1)≠0 by linarith,show ((k:ℝ)+1)≠0 by positivity]
  <;> ring

theorem A_strict_step {n k : ℕ} (hk : 0 < k) (hkn : k < n) : A (n-1) k<A n k := by
  have hc:=A_lt_one (show 0 < n-1 by omega) hk (show k≤n-1 by omega)
  rw [←A_step hk hkn]
  exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr hc) (sq_pos_of_pos (by exact_mod_cast (show 0 < n by omega))))

theorem A_top_face {n : ℕ} (hn : 0 < n) : A n (n-1)=1/(n:ℝ)^2 := by
  unfold A; rw [Nat.cast_sub (show 1≤n by omega),Nat.cast_one]; ring_nf

end BF
