import BinLimits
open Set Filter Topology MeasureTheory
namespace AK
noncomputable section
variable {d : ℕ} [MeasurableSpace (Config d)]
variable (μ : Measure (Config d)) [IsProbabilityMeasure μ]
variable (U : ℕ→ℝ→Measure (Config d))
lemma max_mono_count (s a : ℝ) {k l : ℕ} (h : k≤l) : maxP μ s a l≤maxP μ s a k := by
  apply measureReal_mono (h₂:=measure_ne_top μ _)
  intro S hs
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hs
  refine Set.mem_iUnion.mpr ⟨l-k+j,?_⟩
  have he : k+(l-k+j)=l+j := by omega
  simpa only [he] using hj
lemma rate_left_below {c : ℝ} {J : ℝ→ℝ} (hR : RateData c J) {a t : ℝ} (ha : a∈Ioo 0 c)
    (ht : rate J a<t) : ∃ b∈Ioo 0 a,rate J b<t := by
  have hC : ContinuousAt (rate J) a := (hR.continuous a ha.1).continuousAt (Ioi_mem_nhds ha.1)
  have H := hC.tendsto.eventually_lt_const ht
  have hI : ∀ᶠ b in 𝓝[<] a,b∈Ioo 0 a := Ioo_mem_nhdsLT ha.1
  exact (hI.and (H.filter_mono nhdsWithin_le_nhds)).exists
lemma floor_upper_compare (hd : 1≤d) {u : ℝ} (hu : u=1 ∨ u= -1) {b' b : ℝ} (hb : b'<b) :
    ∀ᶠ n : ℕ in atTop, ⌊b'*Real.log (sideD d u n ^ d)⌋₊≤⌊b*Real.log n⌋₊ := by
  have H := (log_side hd hu).const_mul b'
  rw [mul_one] at H
  filter_upwards [H.eventually_lt_const hb,eventually_ge_atTop (2:ℕ)] with n hn h2
  rw [←mul_div_assoc] at hn
  exact Nat.floor_mono ((div_lt_iff₀ (Real.log_pos (by exact_mod_cast (show 1<n by omega)))).mp hn).le
lemma floor_lower_compare (hd : 1≤d) {u : ℝ} (hu : u=1 ∨ u= -1) {b' b : ℝ} (hb : b<b') :
    ∀ᶠ n : ℕ in atTop, ⌊b*Real.log n⌋₊≤⌊b'*Real.log (sideD d u n ^ d)⌋₊ := by
  have H := (log_side hd hu).const_mul b'
  rw [mul_one] at H
  filter_upwards [H.eventually_const_lt hb,eventually_ge_atTop (2:ℕ)] with n hn h2
  rw [←mul_div_assoc] at hn
  exact Nat.floor_mono ((lt_div_iff₀ (Real.log_pos (by exact_mod_cast (show 1<n by omega)))).mp hn).le
variable {K v c g : ℝ} {J : ℝ→ℝ}
variable (hPPP : PPPBasic μ) (hM : MomentData μ K v) (hd : 1≤d)
variable (hA : AKOpen μ c) (hV : VergesData μ g J)
variable (hU : UniformBasic U) (hPair : PairData μ U)
include μ hPPP hM hd hA hV hU hPair in
theorem bin_max_upper {a b : ℝ} (ha : a∈Ioo 0 c) (hb : 0<b) (ht : 1/b<rate J a) :
    Tendsto (fun n => binMaxP U n ⌊b*Real.log n⌋₊ a) atTop (𝓝 0) := by
  have hR := rateData μ hA hV
  obtain ⟨a',hA',hI⟩ := rate_right_above hR ha ht
  obtain ⟨t,htt,hti⟩ := exists_between hI
  have htpos := (one_div_pos.mpr hb).trans htt
  let b' := 1/t
  have hb' : 0<b' := one_div_pos.mpr htpos
  have hbb : b'<b := by
    have H := one_div_lt_one_div_of_lt (one_div_pos.mpr hb) htt
    simpa [b',one_div] using H
  have H := max_upper μ hPPP hM hd hA hV (side_lim 1 hd) ⟨ha.1.trans hA'.1,hA'.2⟩ hb'
    (show 1/b'<rate J a' by simpa [b',one_div] using hti)
  apply scaled_upper_zero (kD_lim d 1) hA'.1 (kD_err hd (Or.inl rfl)) H
  filter_upwards [eventually_ge_atTop (2:ℕ),floor_upper_compare hd (Or.inl rfl) hbb] with n hn hf
  letI : IsProbabilityMeasure (U n (rootSide d n)) := hU.prob _ _
  refine ⟨measureReal_nonneg,?_⟩
  intro hc
  have H' := binmax_upper μ U hPPP hPair hd (show 0<n by omega) (kD_sign hd hn).2.2 ⌊b*Real.log n⌋₊ a
  exact H'.trans (add_le_add ((max_mono_cost μ _ _ hc).trans (max_mono_count μ _ _ hf)) le_rfl)
include μ hPPP hM hd hA hV hU hPair in
theorem bin_max_lower {a b : ℝ} (ha : a∈Ioo 0 c) (hb : 0<b) (ht : rate J a<1/b) :
    Tendsto (fun n => binMaxP U n ⌊b*Real.log n⌋₊ a) atTop (𝓝 1) := by
  have hR := rateData μ hA hV
  obtain ⟨a',hA',hI⟩ := rate_left_below hR ha ht
  have hac : a'<c := hA'.2.trans ha.2
  obtain ⟨t,hti,htt⟩ := exists_between hI
  have hp : 0<rate J a' := mul_pos hA'.1 (hR.above _ (one_div_lt_one_div_of_lt hA'.1 hac))
  have htpos := hp.trans hti
  let b' := 1/t
  have hb' : 0<b' := one_div_pos.mpr htpos
  have hbb : b<b' := by
    have H := one_div_lt_one_div_of_lt htpos htt
    simpa [b',one_div] using H
  have H := max_lower μ hPPP hM hd hA hV (side_lim (-1) hd) ⟨hA'.1,hac⟩ hb'
    (show rate J a'<1/b' by simpa [b',one_div] using hti)
  apply scaled_lower_one (kD_lim d (-1)) hA'.2 (kD_err hd (Or.inr rfl)) H
  filter_upwards [eventually_ge_atTop (2:ℕ),floor_lower_compare hd (Or.inr rfl) hbb] with n hn hf
  letI : IsProbabilityMeasure (U n (rootSide d n)) := hU.prob _ _
  refine ⟨measureReal_le_one,?_⟩
  intro hc
  have H' := binmax_lower μ U hPPP hPair hd (show 0<n by omega) (kD_sign hd hn).1 (kD_sign hd hn).2.1 ⌊b*Real.log n⌋₊ a
  have hh := (max_mono_count μ (sideD d (-1) n) a' hf).trans (max_mono_cost μ _ _ hc)
  exact hh.trans (sub_le_iff_le_add.mp H')
end
end AK
