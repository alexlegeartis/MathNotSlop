import Local
open Finset
namespace DivisorMode
lemma stepM (t : ℝ) (ht : 0 ≤ t) (M : ℕ) :
    t^M * (t + M) ≤ t*(t+1)^M := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,pow_succ]; push_cast
    nlinarith only [mul_le_mul_of_nonneg_right ih (show 0 ≤ t+1 by positivity),
      show 0 ≤ t^m * (m:ℝ) by positivity]

lemma negRadius {z : ℂ} {M : ℕ} (hz : ‖z‖ ≤ (M:ℝ)) (l : ℕ) :
    ‖negBinom z l‖ ≤ ((l:ℝ)+1)^M := by
  unfold negBinom; rw [norm_div,norm_prod]; simp only [Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : 0<(l.factorial:ℝ))).mpr
  induction l with
  | zero => simp
  | succ l ih =>
    rw [prod_range_succ, Nat.factorial_succ]; push_cast
    have H : ‖(l:ℂ)-z‖ ≤ (l:ℝ)+1+M := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_natCast]; linarith
    refine (mul_le_mul ih H (norm_nonneg _) (by positivity)).trans ?_
    have h := mul_le_mul_of_nonneg_right (stepM ((l:ℝ)+1) (by positivity) M)
      (show 0 ≤ (l.factorial:ℝ) by positivity)
    linarith only [h]

lemma localRadius {z : ℂ} {M : ℕ} (hz : ‖z‖ ≤ (M:ℝ)) (e : ℕ) :
    ‖localA z e‖ ≤ ((e:ℝ)+1)^M := by
  unfold localA; rw [norm_pow]
  have h : (2:ℝ)^val (e+1) ≤ (e:ℝ)+1 := by
    exact_mod_cast Nat.le_of_dvd (by omega : 0<e+1)
      (show 2^(val (e+1)) ∣ e+1 from Nat.ordProj_dvd (e+1) 2)
  have hm : (M:ℝ) ≤ 2^M := by
    have aux (n : ℕ) : (n:ℝ)+1 ≤ 2^n := by
      induction n with
      | zero => norm_num
      | succ n ih => rw [pow_succ]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
    linarith [aux M]
  refine (pow_le_pow_left₀ (norm_nonneg z) (hz.trans hm) _).trans ?_
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) h _

lemma resRadius {M : ℕ} (L : ℂ → ℕ → ℂ) {z : ℂ} (hz : ‖z‖ ≤ (M:ℝ))
    (hL : ∀ i, ‖L z i‖ ≤ ((i:ℝ)+1)^M) (e : ℕ) :
    ‖residual L z e‖ ≤ ((e:ℝ)+1)^(M+M+1) := by
  unfold residual
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _l ∈ range (e+1), ((e:ℝ)+1)^(M+M) := by
      apply sum_le_sum; intro l hl
      have hle : l ≤ e := Nat.lt_succ_iff.mp (mem_range.mp hl)
      rw [norm_mul,pow_add]
      apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
      · exact (negRadius hz l).trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hle) _)
      · exact (hL _).trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ (Nat.sub_le e l)) _)
    _ = _ := by simp [pow_succ,mul_comm]
end DivisorMode
