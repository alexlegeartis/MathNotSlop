import Rate
open Set Filter Topology
namespace AK
noncomputable section
variable {c d C : ℝ} {J r : ℝ → ℝ}
lemma RateData.root_zero (h : RateData c J)
    (hr : ∀ q, 0 < q → r q ∈ Ioo 0 c ∧ rate J (r q) = 1/q) :
    Tendsto r (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  have hp : ∀ᶠ q in 𝓝[>] (0:ℝ), 0 < q := self_mem_nhdsWithin
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_,?_⟩,hp.mono (fun q hq => (hr q hq).1.1)⟩
  · intro b hb
    exact hp.mono (fun q hq => hb.trans (hr q hq).1.1)
  · intro b hb
    by_cases hbc : b < c
    · have ht : Tendsto (fun q : ℝ => 1/q) (𝓝[>] (0:ℝ)) atTop := by
        simpa only [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
      filter_upwards [hp, ht.eventually (eventually_gt_atTop (rate J b))] with q hq hgt
      have hh : rate J b < rate J (r q) := by rw [(hr q hq).2]; exact hgt
      exact lt_of_not_ge (fun he => (not_le_of_gt hh)
        (h.anti.antitoneOn ⟨hb,hbc⟩ (hr q hq).1 he))
    exact hp.mono (fun q hq => (hr q hq).1.2.trans_le (le_of_not_gt hbc))

lemma RateData.root_log (h : RateData c J) (hd : 0 < d)
    (hr : ∀ q, 0 < q → r q ∈ Ioo 0 c ∧ rate J (r q) = 1/q)
    (hb : ∀ᶠ a in 𝓝[>] (0:ℝ), |rate J a - d * Real.log (1/a)| ≤ C) :
    Tendsto (fun q => q * Real.log (r q)) (𝓝[>] (0:ℝ)) (𝓝 (-1/d)) := by
  have hz : Tendsto (fun q : ℝ => q*C) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds :
      𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ))).mul_const C
  have he : Tendsto (fun q => 1 + d * (q * Real.log (r q))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have H : ∀ᶠ q in 𝓝[>] (0:ℝ), |1 + d * (q * Real.log (r q))| ≤ q*C := by
      filter_upwards [(h.root_zero hr).eventually hb, self_mem_nhdsWithin] with q hq hpos
      have qp : 0 < q := hpos
      rw [(hr q qp).2,one_div (r q),Real.log_inv] at hq
      have ht := mul_le_mul_of_nonneg_left hq qp.le
      rw [show 1 + d * (q * Real.log (r q)) = q * (1/q - d * -Real.log (r q)) by
        field_simp
        <;> ring, abs_mul, abs_of_pos qp]
      exact ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun q => -(q*C)) (𝓝[>] (0:ℝ)) (𝓝 0) by simpa only [neg_zero] using hz.neg) hz
      (H.mono fun _ hq => (abs_le.mp hq).1) (H.mono fun _ hq => (abs_le.mp hq).2)
  have ht := (he.sub_const 1).div_const d
  simp only [zero_sub,add_sub_cancel_left] at ht
  simpa only [mul_div_cancel_left₀ _ hd.ne'] using ht
end
end AK
