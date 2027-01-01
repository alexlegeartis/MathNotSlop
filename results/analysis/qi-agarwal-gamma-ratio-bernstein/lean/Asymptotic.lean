import RealCore
open Set Filter Topology
namespace GammaRatio
noncomputable section

lemma ratio_near_zero {h:ℝ} (hh:0<h) : Tendsto (fun x:ℝ=>ratio h x/x) (𝓝[>]0) (𝓝 (Real.Gamma h)) := by
  have hn : ContinuousAt (fun x:ℝ=>Real.Gamma (x+h)) 0 := by
    have hc : ContinuousAt (fun x:ℝ=>x+h) 0 := continuousAt_id.add continuousAt_const
    have hg : ContinuousAt Real.Gamma ((fun x:ℝ=>x+h) 0) := (gamma_diff (show 0<(0:ℝ)+h by linarith)).continuousAt
    exact ContinuousAt.comp (f:=fun x:ℝ=>x+h) (x:=0) hg hc
  have hd : ContinuousAt (fun x:ℝ=>Real.Gamma (x+1)) 0 := by
    have hc : ContinuousAt (fun x:ℝ=>x+1) 0 := continuousAt_id.add continuousAt_const
    have hg : ContinuousAt Real.Gamma ((fun x:ℝ=>x+1) 0) := (gamma_diff (show 0<(0:ℝ)+1 by norm_num)).continuousAt
    exact ContinuousAt.comp (f:=fun x:ℝ=>x+1) (x:=0) hg hc
  have hlim : Tendsto (fun x:ℝ=>Real.Gamma (x+h)/Real.Gamma (x+1)) (𝓝[>]0) (𝓝 (Real.Gamma h)) := by
    have ht := ((hn.div hd (by simp [Real.Gamma_one])).tendsto).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
    convert ht using 1 <;> first | rfl | (funext x; rfl) | simp [Real.Gamma_one,Pi.div_apply]
  apply hlim.congr'
  filter_upwards [show ∀ᶠ x:ℝ in 𝓝[>]0,0<x from self_mem_nhdsWithin] with x hx
  unfold ratio
  rw [Real.Gamma_add_one hx.ne']
  field_simp [hx.ne',(Real.Gamma_pos_of_pos hx).ne']

lemma power_ratio_factor {h x:ℝ} (hh:0<h) (hx:0<x) (a b:ℝ) :
    R h a x/x = (ratio h x/x^b)^a*x^(b*a-1) := by
  unfold R
  rw [Real.div_rpow (ratio_pos hh hx).le (Real.rpow_nonneg hx.le _),Real.rpow_sub hx,
    Real.rpow_mul hx.le,Real.rpow_one]
  field_simp [hx.ne',(Real.rpow_pos_of_pos hx b).ne',(Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hx b) a).ne']

lemma R_div_zero {h a:ℝ} (hh:0<h) (ha:1<a) :
    Tendsto (fun x:ℝ=>R h a x/x) (𝓝[>]0) (𝓝 0) := by
  have hp := (ratio_near_zero hh).rpow_const (p:=a) (Or.inl (Real.Gamma_pos_of_pos hh).ne')
  have hz : Tendsto (fun x:ℝ=>x^(a-1)) (𝓝[>]0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (sub_pos.mpr ha)
  have hlim := hp.mul hz
  rw [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [show ∀ᶠ x:ℝ in 𝓝[>]0,0<x from self_mem_nhdsWithin] with x hx
  simpa only [Real.rpow_one,one_mul] using (power_ratio_factor hh hx a 1).symm
lemma R_div_top (gp:GammaTheory) {h a:ℝ} (hh:0<h) (ha:1<h*a) :
    Tendsto (fun x:ℝ=>R h a x/x) atTop atTop := by
  have hp := (gp.ratio_top h hh).rpow_const (p:=a) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hp
  have ht := tendsto_rpow_atTop (sub_pos.mpr ha)
  have hlim := hp.pos_mul_atTop one_pos ht
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (power_ratio_factor hh hx a h).symm

lemma antitone_positive_not_zero {f:ℝ→ℝ} (hanti:AntitoneOn f (Ioi 0))
    (hpos:0<f 1) (hl:Tendsto f (𝓝[>]0) (𝓝 0)) : False := by
  have hev : ∀ᶠ x:ℝ in 𝓝[>]0, f 1≤f x := by
    filter_upwards [show ∀ᶠ x:ℝ in 𝓝[>]0,0<x from self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with x hx hx'
    exact hanti hx (show (1:ℝ)∈Ioi 0 from (zero_lt_one : (0:ℝ)<1)) (le_of_lt hx')
  have hh := le_of_tendsto_of_tendsto tendsto_const_nhds hl hev
  linarith
lemma antitone_not_top {f:ℝ→ℝ} (hanti:AntitoneOn f (Ioi 0)) (hl:Tendsto f atTop atTop) : False := by
  have hgt := hl.eventually (eventually_gt_atTop (f 1))
  obtain ⟨x,hx,hx'⟩ := ((eventually_ge_atTop (1:ℝ)).and hgt).exists
  exact (not_lt_of_ge (hanti (show (1:ℝ)∈Ioi 0 from (zero_lt_one : (0:ℝ)<1)) (show x∈Ioi 0 from zero_lt_one.trans_le hx) hx)) hx'

lemma bf_necessary (ct:ClassesTheory) (gp:GammaTheory) {h a:ℝ} (hh:0<h) (ha:0<a)
    (hf:BF (R h a)) : a≤1 ∧ h*a≤1 := by
  have hanti := ct.bf_ratio_anti _ hf
  constructor
  · by_contra! hbad
    apply antitone_positive_not_zero hanti _ (R_div_zero hh hbad)
    simpa using R_pos hh a zero_lt_one
  · by_contra! hbad
    exact antitone_not_top hanti (R_div_top gp hh hbad)

/-- The two exact classification statements, all positive real h,a. -/
theorem exact_classification (p:LogGammaPrior) (lp:LaplaceTheory) (ct:ClassesTheory)
    (gp:GammaTheory) (cv:KernelLogConvex) {h a:ℝ} (hh:0<h) (ha:0<a) :
    (BF (R h a) ↔ a≤min 1 (1/h)) ∧ (CBF (R h a) ↔ a≤1/(⌈h⌉₊:ℝ)) := by
  constructor
  · constructor
    · intro hf
      obtain ⟨h1,h2⟩:=bf_necessary ct gp hh ha hf
      exact le_min h1 ((le_div_iff₀ hh).2 (by linarith))
    · intro hf
      exact bf_sufficient p lp ct gp cv hh ha (hf.trans (min_le_left _ _))
        (by have h2: a≤1/h:=hf.trans (min_le_right _ _); have h3: a*h≤1:=(le_div_iff₀ hh).1 h2; linarith)
  · have hm:0<(⌈h⌉₊:ℝ) := by exact_mod_cast ceil_pos hh
    constructor
    · intro hf
      obtain ⟨h1,h2⟩:=bf_necessary ct gp hh ha (ct.cbf_bf _ hf)
      exact (le_div_iff₀ hm).2 (pick_necessary_within_BF p hh ha h1 h2 hf)
    · intro hf
      exact pick_sufficient p hh ha ((le_div_iff₀ hm).1 hf)

end
end GammaRatio
