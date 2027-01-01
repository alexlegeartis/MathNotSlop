import DePoisson
open Filter Topology
namespace AK
variable {X Y m : ℕ → ℝ} {q : ℝ}

lemma transfer_finite (hx : ∀ᶠ n in atTop, X n ≠ 0)
    (hy : Tendsto (fun n => Y n / X n) atTop (𝓝 1))
    (hm : Tendsto (fun n => m n / X n) atTop (𝓝 q)) :
    Tendsto (fun n => m n / Y n) atTop (𝓝 q) := by
  have H := hm.mul (hy.inv₀ one_ne_zero)
  rw [inv_one,mul_one] at H
  refine H.congr' ?_
  filter_upwards [hx] with n hn
  change m n / X n * (Y n / X n)⁻¹ = _
  rw [inv_div,div_mul_div_cancel₀ hn]

lemma transfer_infinite (hx : ∀ᶠ n in atTop, X n ≠ 0)
    (hy : Tendsto (fun n => Y n / X n) atTop (𝓝 1))
    (hm : Tendsto (fun n => m n / X n) atTop atTop) :
    Tendsto (fun n => m n / Y n) atTop atTop := by
  have H := hy.inv₀ one_ne_zero
  rw [inv_one] at H
  refine (hm.atTop_mul_pos zero_lt_one H).congr' ?_
  filter_upwards [hx] with n hn
  change m n / X n * (Y n / X n)⁻¹ = _
  rw [inv_div,div_mul_div_cancel₀ hn]

lemma vol_side {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : u = 1 ∨ u = -1) :
    Tendsto (fun n : ℕ => sideD d u n ^ d / (n:ℝ)) atTop (𝓝 1) := by
  refine (int_lim u).congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [side_pow hd hu hn,mul_div_cancel_right₀ _ hn'.ne']
end AK
