import Peak
open Real Filter Topology
namespace TouchPeak
lemma sqrt_moment {w x S C r : ℕ → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hx : ∀ j, 0 < x j)
    (hs : ∀ n : ℕ, HasSum (fun j => w j*x j^n) (S n))
    (hc : ∀ n : ℕ, HasSum (fun j => w j*x j^n/√(x j)) (C n))
    (hp : ∀ n, 0 < S n) (hr : ∀ n, 0 < r n)
    (hf : Tendsto (fun n => S (n+1)/(r n*S n)) atTop (𝓝 1))
    (hb : Tendsto (fun n => r n*S (n-1)/S n) atTop (𝓝 1)) :
    Tendsto (fun n => √(r n)*C n/S n) atTop (𝓝 1) := by
  have L := (hf.const_sub 3).div_const 2
  have U := (hb.const_add 1).div_const 2
  norm_num at L U
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' L U ?_ ?_
  · filter_upwards with n
    have rr := hr n
    have ss := hp n
    have H : 3*S n - (1/r n)*S (n+1) ≤ (2*√(r n))*C n := by
      refine hasSum_le ?_ (((hs n).mul_left 3).sub ((hs (n+1)).mul_left (1/r n)))
        ((hc n).mul_left (2*√(r n)))
      intro j
      have xx := hx j
      have ht := (sqrt_sandwich (div_pos xx rr)).1
      rw [Real.sqrt_div xx.le,div_div_eq_mul_div,one_mul] at ht
      have E := mul_le_mul_of_nonneg_left ht (mul_nonneg (hw j) (pow_nonneg xx.le n))
      change 3*(w j*x j^n) - 1/r n*(w j*x j^(n+1)) ≤ 2*√(r n)*(w j*x j^n/√(x j))
      rw [pow_succ]
      simp only [div_eq_mul_inv] at E ⊢
      nlinarith
    change (3-S (n+1)/(r n*S n))/2 ≤ √(r n)*C n/S n
    rw [← div_div,div_le_div_iff₀ (by norm_num : (0:ℝ)<2) ss,sub_mul,div_mul_cancel₀ _ ss.ne']
    simp only [div_eq_mul_inv] at H ⊢
    nlinarith
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have rr := hr n
    have ss := hp n
    have H : (2*√(r n))*C n ≤ S n + r n*S (n-1) := by
      refine hasSum_le ?_ ((hc n).mul_left (2*√(r n))) ((hs n).add ((hs (n-1)).mul_left (r n)))
      intro j
      have xx := hx j
      have ht := (sqrt_sandwich (div_pos xx rr)).2
      rw [Real.sqrt_div xx.le,div_div_eq_mul_div,one_mul,div_div_eq_mul_div,one_mul] at ht
      have E := mul_le_mul_of_nonneg_left ht (mul_nonneg (hw j) (pow_nonneg xx.le n))
      have he : x j ^ n / x j = x j ^ (n-1) := by
        conv_lhs => lhs; rw [← Nat.sub_add_cancel hn,pow_succ]
        exact mul_div_cancel_right₀ _ xx.ne'
      change 2*√(r n)*(w j*x j^n/√(x j)) ≤ w j*x j^n + r n*(w j*x j^(n-1))
      rw [← he]
      simp only [div_eq_mul_inv] at E ⊢
      nlinarith
    change √(r n)*C n/S n ≤ (1+r n*S (n-1)/S n)/2
    rw [div_le_div_iff₀ ss (by norm_num : (0:ℝ)<2),add_mul,div_mul_cancel₀ _ ss.ne']
    linarith
end TouchPeak
