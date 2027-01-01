import PBounds
import LocalLimit
open Real Set Filter
open scoped Classical Topology
namespace Seiffert
noncomputable section

theorem lowerG_M_quad {r:ℝ} (hr:r≠0) :
    Tendsto (fun t=>(lowerG t-M r t)/t^2) (𝓝[>] (0:ℝ)) (𝓝 ((1-3*r)/6)) := by
  have H := (P_quad_limit.const_mul 2).sub (M_quad_limit hr)
  have he : 2*(-(1:ℝ)/6)-(r-1)/2=(1-3*r)/6 := by ring
  rw [he] at H
  apply H.congr'
  exact Eventually.of_forall (fun t => by unfold lowerG; ring)

theorem s_limit_zero : Tendsto sOrder (𝓝[>] (0:ℝ)) (𝓝 (1/3)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    by_cases h:a≤0
    · filter_upwards [near_zero_interval] with t ht
      exact lt_of_le_of_lt h (s_spec ht).1.1
    · have hp : 0<(1-3*a)/6 := by linarith
      have H := (lowerG_M_quad (r:=a) (by linarith)).eventually (lt_mem_nhds hp)
      filter_upwards [near_zero_interval,H] with t ht hh
      have hgap : M a t<lowerG t := by
        by_contra! hle
        exact (not_le_of_gt hh) (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sq_nonneg t))
      rw [←(s_spec ht).2] at hgap
      exact (M_order_strict ht.1 ht.2).lt_iff_lt.1 hgap
  · intro b hb
    have hb0 : b≠0 := by linarith
    have hn : (1-3*b)/6<0 := by linarith
    have H := (lowerG_M_quad hb0).eventually (gt_mem_nhds hn)
    filter_upwards [near_zero_interval,H] with t ht hh
    have hgap : lowerG t<M b t := by
      by_contra! hle
      exact (not_le_of_gt hh) (div_nonneg (sub_nonneg.mpr hle) (sq_nonneg t))
    rw [←(s_spec ht).2] at hgap
    exact (M_order_strict ht.1 ht.2).lt_iff_lt.1 hgap

theorem near_one_interval : ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ), t∈Ioo 0 1 := by
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht ht0
  exact ⟨ht0,ht⟩

theorem M_end_lt {a b:ℝ} (ha:0<a) (hab:a<b) : M a 1<M b 1 := by
  rw [M_at_one ha,M_at_one (lt_trans ha hab)]
  exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ)<2)).2 (by linarith [one_div_lt_one_div_of_lt ha hab])

theorem s_limit_one : Tendsto sOrder (𝓝[<] (1:ℝ)) (𝓝 rP) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    by_cases h:a≤0
    · filter_upwards [near_one_interval] with t ht
      exact lt_of_le_of_lt h (s_spec ht).1.1
    · have hM : M a 1<lowerG 1 := by rw [←P_endpoint_eq]; exact M_end_lt (lt_of_not_ge h) ha
      have he := (M_cont_pos (lt_of_not_ge h)).continuousAt (x:=(1:ℝ)) |>.tendsto |>.eventually_lt lowerG_cont_one.tendsto hM
      filter_upwards [near_one_interval,eventually_nhdsWithin_of_eventually_nhds he] with t ht hz
      rw [←(s_spec ht).2] at hz
      exact (M_order_strict ht.1 ht.2).lt_iff_lt.1 hz
  · intro b hb
    have hr : 0<rP := by linarith [rP_bounds.1]
    have hb0:=lt_trans hr hb
    have hM : lowerG 1<M b 1 := by rw [←P_endpoint_eq]; exact M_end_lt hr hb
    have he := lowerG_cont_one.tendsto.eventually_lt ((M_cont_pos hb0).continuousAt (x:=(1:ℝ))).tendsto hM
    filter_upwards [near_one_interval,eventually_nhdsWithin_of_eventually_nhds he] with t ht hz
    rw [←(s_spec ht).2] at hz
    exact (M_order_strict ht.1 ht.2).lt_iff_lt.1 hz

def cutoff : ℝ := (sOrder (1/2)+1/3)/2

theorem cutoff_bounds : sOrder (1/2)<cutoff ∧ cutoff<1/3 := by unfold cutoff; constructor <;> linarith [s_anchor]

def Kset : Set ℝ := {t | t∈Ioo 0 1 ∧ sOrder t≤cutoff}

theorem Kset_nonempty : Kset.Nonempty := ⟨1/2, by unfold Kset; exact ⟨by norm_num,cutoff_bounds.1.le⟩⟩

theorem Kset_compact : IsCompact Kset := by
  have h0 := s_limit_zero.eventually (lt_mem_nhds cutoff_bounds.2)
  have h1 := s_limit_one.eventually (lt_mem_nhds (show cutoff<rP by linarith [cutoff_bounds.2,rP_bounds.1]))
  obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (show {t | cutoff<sOrder t}∈𝓝[>] (0:ℝ) from h0)
  obtain ⟨b,hb,hb'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (show {t | cutoff<sOrder t}∈𝓝[<] (1:ℝ) from h1)
  let a' := min a (1/4)
  let b' := max b (3/4)
  have ha0 : 0<a' := lt_min ha (by norm_num)
  have hb1 : b'<1 := max_lt hb (by norm_num)
  have hi : Icc a' b' ⊆ Ioo (0:ℝ) 1 := by intro t ht; exact ⟨lt_of_lt_of_le ha0 ht.1,lt_of_le_of_lt ht.2 hb1⟩
  have hsub : Kset⊆Icc a' b' := by
    intro t ht
    have ht' : t∈Ioo (0:ℝ) 1 ∧ sOrder t≤cutoff := ht
    constructor
    · by_contra! hh
      have hs := ha' (show t∈Ioo (0:ℝ) a from ⟨ht'.1.1,lt_of_lt_of_le hh (min_le_left _ _)⟩)
      exact (not_lt_of_ge ht'.2) hs
    · by_contra! hh
      have hs := hb' (show t∈Ioo b (1:ℝ) from ⟨lt_of_le_of_lt (le_max_left _ _) hh,ht'.1.2⟩)
      exact (not_lt_of_ge ht'.2) hs
  have he : Kset = Icc a' b' ∩ {t | sOrder t≤cutoff} := by
    ext t; constructor
    · intro ht; exact ⟨hsub ht,ht.2⟩
    · intro ht; exact ⟨hi ht.1,ht.2⟩
  rw [he]
  have hc : ContinuousOn sOrder (Icc a' b') := fun t ht => (s_cont (hi ht)).continuousWithinAt
  have hcl : IsClosed (Icc a' b' ∩ sOrder ⁻¹' Iic cutoff) := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  exact isCompact_Icc.of_isClosed_subset hcl inter_subset_left

theorem s_minimum : ∃ t∈Kset, ∀ u∈Ioo (0:ℝ) 1,sOrder t≤sOrder u := by
  have hc : ContinuousOn sOrder Kset := fun t ht => (s_cont ht.1).continuousWithinAt
  obtain ⟨t,ht,hm⟩ := Kset_compact.exists_isMinOn Kset_nonempty hc
  refine ⟨t,ht,?_⟩
  intro u hu
  by_cases hh : sOrder u≤cutoff
  · exact hm (show u∈Kset from ⟨hu,hh⟩)
  · exact ht.2.trans (le_of_not_ge hh)

end
end Seiffert
