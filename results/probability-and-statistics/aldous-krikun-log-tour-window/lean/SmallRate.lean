import Rate
open Filter Topology
namespace AK

lemma occ_lower {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    t/2 ≤ 1 - Real.exp (-t) := by
  rw [Real.exp_neg]
  have h : (Real.exp t)⁻¹ ≤ 1 - t/2 := by
    rw [← one_div,div_le_iff₀ (Real.exp_pos _)]
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (show 0 ≤ 1-t/2 by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hu ht.le]
  linarith

lemma small_rate {J : ℝ → ℝ} {K v : ℝ} {d : ℕ} (hk : 0 < K) (hv : 0 < v) (hd : 1 ≤ d)
    (bounds : ∀ a : ℝ, 0 < a → -Real.log (K*a^d) ≤ rate J a ∧
        rate J a ≤ -Real.log (1-Real.exp (-v*(a/32)^d))) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0:ℝ), |rate J a - d*Real.log (1/a)| ≤ C) ∧
      Tendsto (rate J) (𝓝[>] (0:ℝ)) atTop := by
  have hn : d ≠ 0 := by omega
  have h0 : Tendsto (fun a : ℝ => a) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  constructor
  · let B : ℝ := v/(2*32^d)
    have hB : 0 < B := by unfold B; positivity
    refine ⟨|Real.log K| + |Real.log B|,by positivity,?_⟩
    have H : Tendsto (fun a : ℝ => v*(a/32)^d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa [zero_pow hn] using ((h0.div_const 32).pow d).const_mul v
    filter_upwards [hp,H.eventually_lt_const zero_lt_one] with a ha hu
    obtain ⟨hl,hh⟩ := bounds a ha
    have hb : B*a^d ≤ 1-Real.exp (-v*(a/32)^d) := by
      rw [neg_mul]
      have he : B*a^d = v*(a/32)^d/2 := by unfold B; rw [div_pow]; ring
      rw [he]
      exact occ_lower (by positivity) hu.le
    have he := Real.log_le_log (show 0 < B*a^d by positivity) hb
    rw [Real.log_mul hB.ne' (pow_ne_zero d ha.ne'),Real.log_pow] at he
    rw [Real.log_mul hk.ne' (pow_ne_zero d ha.ne'),Real.log_pow] at hl
    rw [one_div,Real.log_inv,abs_le]
    constructor <;> linarith [le_abs_self (Real.log K), neg_le_abs (Real.log B),
      abs_nonneg (Real.log K),abs_nonneg (Real.log B)]
  · have H : Tendsto (fun a : ℝ => K*a^d) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa [zero_pow hn] using (h0.pow d).const_mul K
      · filter_upwards [hp] with a ha
        change 0 < K*a^d
        positivity
    exact tendsto_atTop_mono' _ (hp.mono fun a ha => (bounds a ha).1)
      (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp H))
end AK
