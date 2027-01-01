import Cuts
open Set Filter Topology MeasureTheory
namespace AK
noncomputable section
variable {d : ℕ} [MeasurableSpace (Config d)]
variable (μ : Measure (Config d)) [IsProbabilityMeasure μ]
variable (U : ℕ→ℝ→Measure (Config d))
lemma bounded_fit (hd : 1≤d) {side : ℕ→ℝ} {m : ℕ→ℕ}
    (hs : Tendsto side atTop atTop) {B a : ℝ} (hB : 0<B) (ha : 0<a)
    (h : ∀ᶠ n in atTop, (m n:ℝ)≤B*Real.log (Vol d side n)) :
    ∀ᶠ n in atTop, 2*a*(m n:ℝ)≤side n := by
  have H : Tendsto (fun n => Real.log (Vol d side n)/side n) atTop (𝓝 0) := by
    have H' : Tendsto (fun n => Real.log (side n)/side n) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hs
    simpa only [Vol,Real.log_pow,mul_div_assoc,mul_zero] using H'.const_mul (d:ℝ)
  have L : Tendsto (fun n => (2*a*B)*(Real.log (Vol d side n)/side n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using H.const_mul (2*a*B)
  filter_upwards [h,hs.eventually (eventually_gt_atTop 0),
    L.eventually_lt_const zero_lt_one] with n hn hsn hl
  rw [←mul_div_assoc,div_lt_iff₀ hsn,one_mul] at hl
  have H' := mul_le_mul_of_nonneg_left hn (show 0≤2*a by positivity)
  linarith only [H',hl]
/-- A single strict upper cutoff below c works for any eventually bounded
    logarithmic ratio, without assuming that ratio has a limit. -/
theorem poisson_bounded_high {K v c g : ℝ} {J : ℝ→ℝ}
    (hPPP : PPPBasic μ) (hM : MomentData μ K v) (hd : 1≤d)
    (hA : AKOpen μ c) (hV : VergesData μ g J)
    {side : ℕ→ℝ} {m : ℕ→ℕ} (hside : Tendsto side atTop atTop)
    (hm : Tendsto m atTop atTop) {B : ℝ} (hB : 0<B)
    (h : ∀ᶠ n in atTop, (m n:ℝ)≤B*Real.log (Vol d side n)) :
    ∃ a∈Ioo 0 c,Tendsto (fun n => tourP μ (side n) (m n) a) atTop (𝓝 1) := by
  obtain ⟨a,⟨ha,he⟩,_⟩ := rate_root μ hPPP hM hd hA hV (show 0<2*B by positivity)
  have ht : ∀ᶠ n in atTop, 1/B≤Real.log (Vol d side n)/(m n:ℝ) := by
    filter_upwards [hm.eventually (eventually_gt_atTop 0),h] with n hn hb
    apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).2
    rw [one_div,mul_comm B⁻¹,←div_eq_mul_inv,div_le_iff₀ hB]
    simpa [mul_comm] using hb
  refine ⟨a,ha,high_cut μ hPPP hM hd hV hside hm ht ha.1 ?_ (bounded_fit hd hside hB ha.1 h)⟩
  rw [he]
  exact one_div_lt_one_div_of_lt hB (by linarith)
theorem poisson_bounded_no_limit {K v c g : ℝ} {J : ℝ→ℝ}
    (hPPP : PPPBasic μ) (hM : MomentData μ K v) (hd : 1≤d)
    (hA : AKOpen μ c) (hV : VergesData μ g J)
    {side : ℕ→ℝ} {m : ℕ→ℕ} (hside : Tendsto side atTop atTop)
    (hm : Tendsto m atTop atTop) {B : ℝ} (hB : 0<B)
    (h : ∀ᶠ n in atTop, (m n:ℝ)≤B*Real.log (Vol d side n)) :
    ¬TourLimit μ side m c := by
  obtain ⟨a,ha,H⟩ := poisson_bounded_high μ hPPP hM hd hA hV hside hm hB h
  intro hlim
  have HH := tendsto_nhds_unique (hlim.1 a ha.2) H
  norm_num at HH
theorem bin_bounded_no_limit {K v c g : ℝ} {J : ℝ→ℝ}
    (hPPP : PPPBasic μ) (hM : MomentData μ K v) (hd : 1≤d)
    (hA : AKOpen μ c) (hV : VergesData μ g J)
    (hU : UniformBasic U) (hPair : PairData μ U)
    {m : ℕ→ℕ} (hm : Tendsto m atTop atTop) {B : ℝ} (hB : 0<B)
    (h : ∀ᶠ n in atTop, (m n:ℝ)≤B*Real.log n) : ¬BinTourLimit U m c := by
  have hb : ∀ᶠ n in atTop, (m n:ℝ)≤(2*B)*Real.log (Vol d (sideD d (-1)) n) := by
    filter_upwards [h,eventually_ge_atTop (2:ℕ),
      (log_side hd (Or.inr rfl)).eventually_const_lt (show (1/2:ℝ)<1 by norm_num)] with n hn h2 hl
    have hlog : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    have hh := (lt_div_iff₀ hlog).mp hl
    change 1/2*Real.log n < Real.log (Vol d (sideD d (-1)) n) at hh
    exact hn.trans (by nlinarith [mul_pos (show 0<2*B by positivity) (sub_pos.mpr hh)])
  obtain ⟨a,ha,H⟩ := poisson_bounded_high μ hPPP hM hd hA hV (side_lim (-1) hd) hm
    (show 0<2*B by positivity) hb
  obtain ⟨b,hab,hbc⟩ := exists_between ha.2
  have L : Tendsto (fun n => binP U n (m n) b) atTop (𝓝 1) := by
    apply scaled_lower_one (kD_lim d (-1)) hab (kD_err hd (Or.inr rfl)) H
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    letI : IsProbabilityMeasure (U n (rootSide d n)) := hU.prob _ _
    refine ⟨measureReal_le_one,?_⟩
    intro hk
    have HH := bin_lower μ U hPPP hPair hd (show 0<n by omega) (kD_sign hd hn).1 (kD_sign hd hn).2.1 (m n) b
    exact (tour_mono μ (sideD d (-1) n) (m n) hk).trans (sub_le_iff_le_add.mp HH)
  intro hlim
  have HH := tendsto_nhds_unique (hlim.1 b hbc) L
  norm_num at HH
end
end AK
