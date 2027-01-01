import SmallProb
import Rate
import Identify
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
open Set Filter Topology MeasureTheory
namespace AK
noncomputable section
variable {d : ℕ} [MeasurableSpace (Config d)]
variable (μ : Measure (Config d)) [IsProbabilityMeasure μ]
/-- AK Theorem 2.1(b,e), expressed as cuts of the actual open-route cost. -/
structure AKOpen (c : ℝ) : Prop where
  cpos : 0<c
  low : ∀ a, 0<a → a<c → Tendsto (openP μ a) atTop (𝓝 0)
  high : ∀ a, c<a → Tendsto (openP μ a) atTop (𝓝 1)
/-- Verges Theorem 1.4 and Proposition 5.2, unit marks. The zero intensity
    threshold is extended continuously by J(0)=0. The length ell is real,
    and count at least ζ ell is exactly count at least its natural ceiling. -/
structure VergesData (g : ℝ) (J : ℝ→ℝ) : Prop where
  gnonneg : 0≤g
  cont : ContinuousOn J (Ici 0)
  convex : ConvexOn ℝ (Ici 0) J
  zero : J g=0
  above : ∀ z,g<z → 0<J z
  open_low : ∀ a, 0<a → a*g<1 → Tendsto (openP μ a) atTop (𝓝 0)
  open_high : ∀ a, 0<a → 1<a*g → Tendsto (openP μ a) atTop (𝓝 1)
  ldp : ∀ ζ : ℝ, 0<ζ → Tendsto (fun ell : ℝ =>
    -Real.log (μ.real (AEvent (d:=d) 0 ⌈ζ*ell⌉₊ ell))/ell) atTop (𝓝 (J ζ))
lemma identify_g {c g : ℝ} {J : ℝ→ℝ} (hA : AKOpen μ c) (hV : VergesData μ g J) : g=1/c := by
  have hg : 0<g := by
    by_contra! h
    have he : g=0 := le_antisymm h hV.gnonneg
    have h0 := hV.open_low (c+1) (by linarith [hA.cpos]) (by simp [he])
    have h1 := hA.high (c+1) (by linarith)
    have H := tendsto_nhds_unique h0 h1
    norm_num at H
  exact identify_open_threshold (openP μ) hA.cpos hg hA.low hA.high hV.open_low hV.open_high
lemma rateData {c g : ℝ} {J : ℝ→ℝ} (hA : AKOpen μ c) (hV : VergesData μ g J) : RateData c J := by
  have hg := identify_g μ hA hV
  exact ⟨hA.cpos,hV.cont,hV.convex,by rw [←hg]; exact hV.zero,fun z hz => hV.above z (by rwa [hg])⟩
lemma ldp_p {g : ℝ} {J : ℝ→ℝ} (hV : VergesData μ g J) {a : ℝ} (ha : 0<a) :
    Tendsto (fun m : ℕ => -Real.log (p μ m a)/(m:ℝ)) atTop (𝓝 (rate J a)) := by
  have hm : Tendsto (fun m : ℕ => a*(m:ℝ)) atTop atTop := by
    simpa only [mul_comm] using ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const ha)
  have hh := ((hV.ldp (1/a) (one_div_pos.mpr ha)).comp hm).const_mul a
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m h
  change a*(-Real.log (μ.real (AEvent (d:=d) 0 ⌈(1/a)*(a*(m:ℝ))⌉₊ (a*m)))/(a*m))=_
  have he : (1/a)*(a*(m:ℝ))=(m:ℝ) := by field_simp [ha.ne']
  rw [he,Nat.ceil_natCast]
  unfold p
  field_simp [ha.ne',Nat.cast_ne_zero.mpr h.ne']
  <;> ring
lemma rate_envelopes {K v g : ℝ} {J : ℝ→ℝ} (hPPP : PPPBasic μ) (hM : MomentData μ K v)
    (hd : 1≤d) (hV : VergesData μ g J) {a : ℝ} (ha : 0<a) :
    -Real.log (K*a^d) ≤ rate J a ∧ rate J a ≤ -Real.log (1-Real.exp (-v*(a/32)^d)) := by
  have hlim := ldp_p μ hV ha
  have hB : 0<1-Real.exp (-v*(a/32)^d) := by
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hM.vpos) (pow_pos (div_pos ha (by norm_num)) d)))
  constructor
  · apply ge_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    have h := Real.log_le_log (p_pos μ hPPP hM hd m ha) (p_upper_small μ hM m ha)
    rw [Real.log_pow] at h
    apply (le_div_iff₀ (Nat.cast_pos.mpr hm)).2
    linarith
  · apply le_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    have h := Real.log_le_log (pow_pos hB m) (p_lower_small μ hPPP hM hd m ha)
    rw [Real.log_pow] at h
    apply (div_le_iff₀ (Nat.cast_pos.mpr hm)).2
    linarith
lemma p_exp_upper {K v g : ℝ} {J : ℝ→ℝ} (hPPP : PPPBasic μ) (hM : MomentData μ K v)
    (hd : 1≤d) (hV : VergesData μ g J) {a s : ℝ} (ha : 0<a) (hs : s<rate J a) :
    ∀ᶠ m : ℕ in atTop, p μ m a≤Real.exp (-s*m) := by
  filter_upwards [(ldp_p μ hV ha).eventually_const_lt hs,eventually_gt_atTop (0:ℕ)] with m h hm
  have H := (lt_div_iff₀ (Nat.cast_pos.mpr hm)).mp h
  have E := Real.exp_le_exp.mpr (show Real.log (p μ m a)≤-s*m by linarith)
  rwa [Real.exp_log (p_pos μ hPPP hM hd m ha)] at E
lemma p_exp_lower {K v g : ℝ} {J : ℝ→ℝ} (hPPP : PPPBasic μ) (hM : MomentData μ K v)
    (hd : 1≤d) (hV : VergesData μ g J) {a s : ℝ} (ha : 0<a) (hs : rate J a<s) :
    ∀ᶠ m : ℕ in atTop, Real.exp (-s*m)≤p μ m a := by
  filter_upwards [(ldp_p μ hV ha).eventually_lt_const hs,eventually_gt_atTop (0:ℕ)] with m h hm
  have H := (div_lt_iff₀ (Nat.cast_pos.mpr hm)).mp h
  have E := Real.exp_le_exp.mpr (show -s*m≤Real.log (p μ m a) by linarith)
  rwa [Real.exp_log (p_pos μ hPPP hM hd m ha)] at E
end
end AK
