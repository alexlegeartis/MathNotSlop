/-
Local adaptation of the minimum argument in Mathlib.Analysis.Calculus.Darboux.
Copyright (c) 2020 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license, see LICENSE-MATHLIB.txt.
Adapted for the real interval and the present derivative representation.
-/
import Basics

open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Interval
namespace KDC

-- Local form of Darboux's theorem. The following minimum proof follows
-- Yury Kudryashov's Mathlib.Analysis.Calculus.Darboux (2020, Apache 2.0),
-- theorem exists_hasDerivWithinAt_eq_of_gt_of_lt, on the pinned source.
theorem deriv_intermediate {a b : ℝ} {f f' : ℝ→ℝ} (hab : a<b)
    (hf : ∀ x∈Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    {m : ℝ} (hma : f' a < m) (hmb : m < f' b) : m ∈ f' '' Ioo a b := by
  set g : ℝ → ℝ := fun x => f x - m*x
  have hg : ∀ x∈Icc a b, HasDerivWithinAt g (f' x-m) (Icc a b) x := by
    intro x hx
    simpa using! (hf x hx).sub ((hasDerivWithinAt_id x _).const_mul m)
  obtain ⟨c,cmem,hc⟩ : ∃ c ∈ Icc a b, IsMinOn g (Icc a b) c :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) fun x hx => (hg x hx).continuousWithinAt
  have cmem' : c∈Ioo a b := by
    rcases cmem.1.eq_or_lt with (rfl | hac)
    · refine absurd (sub_nonneg.mp (nonneg_of_mul_nonneg_right ?_ (sub_pos.mpr hab))) (not_le_of_gt hma)
      have hh : b-a ∈ posTangentConeAt (Icc a b) a :=
        sub_mem_posTangentConeAt_of_segment_subset (segment_eq_Icc hab.le ▸ Subset.rfl)
      simpa only [ContinuousLinearMap.smulRight_apply,one_apply_eq_self] using!
        hc.localize.hasFDerivWithinAt_nonneg (hg a (left_mem_Icc.mpr hab.le)) hh
    rcases cmem.2.eq_or_lt' with (rfl | hcb)
    · refine absurd (sub_nonpos.mp (nonpos_of_mul_nonneg_right ?_ (sub_lt_zero.mpr hab))) (not_le_of_gt hmb)
      have hh : a-b ∈ posTangentConeAt (Icc a b) b :=
        sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm,segment_eq_Icc hab.le])
      simpa only [ContinuousLinearMap.smulRight_apply,one_apply_eq_self] using!
        hc.localize.hasFDerivWithinAt_nonneg (hg b (right_mem_Icc.mpr hab.le)) hh
    exact ⟨hac,hcb⟩
  use c,cmem'
  rw [← sub_eq_zero]
  have hh : Icc a b ∈ 𝓝 c := by rwa [← mem_interior_iff_mem_nhds,interior_Icc]
  exact (hc.isLocalMin hh).hasDerivAt_eq_zero ((hg c cmem).hasDerivAt hh)

noncomputable def clippedDeriv (P : Data) (f : ℝ→ℝ) (x : ℝ) :=
  derivWithin f (I P) (clip P.a P.b x)

theorem clippedDeriv_eq (P : Data) (f : ℝ→ℝ) {x : ℝ} (hx : x∈I P) :
    clippedDeriv P f x = derivWithin f (I P) x := by simp [clippedDeriv,clip_eq hx]

theorem clippedDeriv_mono (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    Monotone (clippedDeriv P f) := by
  intro x y hxy
  exact hf.1.monotoneOn_derivWithin hf.2.1 (clip_mem P.hab.le x) (clip_mem P.hab.le y) (clip_mono _ _ hxy)

theorem clippedDeriv_bounds (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) (x : ℝ) :
    -P.s≤clippedDeriv P f x ∧ clippedDeriv P f x≤P.s := by
  have hx := clip_mem P.hab.le x
  have hm := hf.1.monotoneOn_derivWithin hf.2.1
  exact ⟨by simpa [hf.2.2.1,clippedDeriv] using hm (I_a P) hx hx.1,
     by simpa [hf.2.2.2,clippedDeriv] using hm hx (I_b P) hx.2⟩

theorem clippedDeriv_surj_interval (P : Data) (f : ℝ→ℝ) (hf : Admissible P f)
    {t : ℝ} (ht : t∈Icc (-P.s) P.s) :
    ∃ x : ℝ,clippedDeriv P f x=t := by
  rcases ht.1.eq_or_lt with ht'|ht'
  · refine ⟨P.a,?_⟩
    rw [clippedDeriv_eq P f (I_a P),hf.2.2.1,ht']
  rcases ht.2.eq_or_lt with ht''|ht''
  · refine ⟨P.b,?_⟩
    rw [clippedDeriv_eq P f (I_b P),hf.2.2.2,← ht'']
  obtain ⟨x,hx,he⟩ := deriv_intermediate P.hab
    (f:=f) (f':=derivWithin f (I P))
    (fun x hx=>(hf.2.1 x hx).hasDerivWithinAt) (by rwa [hf.2.2.1]) (by rwa [hf.2.2.2])
  exact ⟨x,(clippedDeriv_eq P f (Ioo_subset_Icc_self hx)).trans he⟩

theorem clippedDeriv_continuous (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    Continuous (clippedDeriv P f) := by
  let g := clippedDeriv P f
  have hm : Monotone g := clippedDeriv_mono P f hf
  have hbound (x : ℝ) : -P.s≤g x ∧ g x≤P.s := clippedDeriv_bounds P f hf x
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (hm.continuousAt_iff_leftLim_eq_rightLim).mpr
  have hl : leftLim g x = g x := by
    apply le_antisymm (hm.leftLim_le le_rfl)
    by_contra! h
    obtain ⟨z,hz1,hz2⟩ := exists_between h
    have hzmin : -P.s≤leftLim g x := by
      obtain ⟨y,hy⟩ := exists_lt x
      exact (hbound y).1.trans (hm.le_leftLim hy)
    obtain ⟨y,hy⟩ := clippedDeriv_surj_interval P f hf (show z∈Icc (-P.s) P.s from ⟨hzmin.trans hz1.le,hz2.le.trans (hbound x).2⟩)
    change g y=z at hy
    have hyx : y<x := by
      by_contra! hxy
      have hh := hm hxy
      linarith
    have hh := hm.le_leftLim hyx
    linarith
  have hr : rightLim g x = g x := by
    apply le_antisymm _ (hm.le_rightLim le_rfl)
    by_contra! h
    obtain ⟨z,hz1,hz2⟩ := exists_between h
    have hzmax : rightLim g x≤P.s := by
      obtain ⟨y,hy⟩ := exists_gt x
      exact (hm.rightLim_le hy).trans (hbound y).2
    obtain ⟨y,hy⟩ := clippedDeriv_surj_interval P f hf (show z∈Icc (-P.s) P.s from ⟨(hbound x).1.trans hz1.le,hz2.le.trans hzmax⟩)
    change g y=z at hy
    have hxy : x<y := by
      by_contra! hyx
      have hh := hm hyx
      linarith
    have hh := hm.rightLim_le hxy
    linarith
  exact hl.trans hr.symm

theorem derivWithin_continuousOn (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    ContinuousOn (derivWithin f (I P)) (I P) :=
  (clippedDeriv_continuous P f hf).continuousOn.congr (fun _ hx=>(clippedDeriv_eq P f hx).symm)

noncomputable def cdf (P : Data) (f : ℝ→ℝ) (x : ℝ) :=
  (clippedDeriv P f x+P.s)/(2*P.s)
theorem cdf_nonneg (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) (x : ℝ) : 0≤cdf P f x := by
  unfold cdf
  apply div_nonneg
  · have := (clippedDeriv_bounds P f hf x).1; linarith
  · linarith [P.hs]
theorem cdf_monotone (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) : Monotone (cdf P f) := by
  intro x y h
  unfold cdf
  apply div_le_div_of_nonneg_right _ (by linarith [P.hs])
  have := clippedDeriv_mono P f hf h
  linarith
theorem cdf_continuous (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) : Continuous (cdf P f) := by
  unfold cdf
  exact ((clippedDeriv_continuous P f hf).add continuous_const).div_const _
theorem cdf_left (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) {x : ℝ} (hx : x≤P.a) : cdf P f x=0 := by
  have hx' : x≤P.b := hx.trans P.hab.le
  unfold cdf clippedDeriv clip
  rw [min_eq_right hx',max_eq_left hx,hf.2.2.1,neg_add_cancel,zero_div]
theorem cdf_right (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) {x : ℝ} (hx : P.b≤x) : cdf P f x=1 := by
  unfold cdf clippedDeriv clip
  rw [min_eq_left hx,max_eq_right P.hab.le,hf.2.2.2,← two_mul,div_self (by linarith [P.hs])]
noncomputable def stCDF (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) : StieltjesFunction ℝ :=
  ⟨cdf P f,cdf_monotone P f hf,fun x=>(cdf_continuous P f hf).continuousAt.continuousWithinAt⟩

theorem stCDF_bot (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    Tendsto (stCDF P f hf) atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot P.a] with x hx
  exact (cdf_left P f hf hx).symm
theorem stCDF_top (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    Tendsto (stCDF P f hf) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop P.b] with x hx
  exact (cdf_right P f hf hx).symm

theorem stCDF_leftLim (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) (x : ℝ) :
    leftLim (stCDF P f hf) x = cdf P f x :=
  ((cdf_continuous P f hf).continuousAt (x:=x)).continuousWithinAt.leftLim_eq

noncomputable def eta (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) : Measure ℝ :=
  (stCDF P f hf).measure

instance eta_prob (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    IsProbabilityMeasure (eta P f hf) :=
  (stCDF P f hf).isProbabilityMeasure (stCDF_bot P f hf) (stCDF_top P f hf)

instance eta_null (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    NullSingletonClass (eta P f hf) := by
  constructor
  intro x
  unfold eta
  rw [StieltjesFunction.measure_singleton,stCDF_leftLim]
  change ENNReal.ofReal (cdf P f x-cdf P f x)=0
  simp

theorem eta_cdf (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) (x : ℝ) :
    (eta P f hf).real (Iio x) = cdf P f x := by
  unfold eta Measure.real
  rw [StieltjesFunction.measure_Iio _ (stCDF_bot P f hf), stCDF_leftLim,sub_zero,
    ENNReal.toReal_ofReal (cdf_nonneg P f hf x)]

theorem eta_carried_open (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    ∀ᵐ x ∂eta P f hf,x∈Ioo P.a P.b := by
  have hleft : eta P f hf (Iic P.a)=0 := by
    unfold eta
    rw [StieltjesFunction.measure_Iic _ (stCDF_bot P f hf)]
    change ENNReal.ofReal (cdf P f P.a-0)=0
    rw [cdf_left P f hf le_rfl]
    simp
  have hright : eta P f hf (Ici P.b)=0 := by
    unfold eta
    rw [StieltjesFunction.measure_Ici _ (stCDF_top P f hf),stCDF_leftLim,cdf_right P f hf le_rfl]
    simp
  have h₁ : ∀ᵐ x ∂eta P f hf, x∉Iic P.a := by rw [ae_iff]; simpa only [not_not, setOf_mem_eq] using hleft
  have h₂ : ∀ᵐ x ∂eta P f hf, x∉Ici P.b := by rw [ae_iff]; simpa only [not_not, setOf_mem_eq] using hright
  filter_upwards [h₁,h₂] with x hx hy
  exact ⟨lt_of_not_ge hx,lt_of_not_ge hy⟩

theorem eta_carried (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    ∀ᵐ x ∂eta P f hf,x∈I P :=
  (eta_carried_open P f hf).mono fun _ hx=>Ioo_subset_Icc_self hx

#print axioms eta_carried
#print axioms eta_cdf
end KDC
