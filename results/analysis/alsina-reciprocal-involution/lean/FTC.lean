import Finish
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open MeasureTheory Set Filter
open scoped Topology Interval NNReal
noncomputable section
namespace Alsina
lemma LocLip.ac {f : ℝ→ℝ} (L : LocLip f) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    AbsolutelyContinuousOnInterval f a b := by
  let l := min a b
  let r := max a b
  have hl : 0<l := lt_min ha hb
  have hlr : l≤r := (min_le_left ..).trans (le_max_left ..)
  obtain ⟨C,hC,HC⟩ := L l r hl hlr
  let K : ℝ≥0 := ⟨C,hC⟩
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K:=K)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  change x∈Icc l r at hx
  change y∈Icc l r at hy
  rw [Real.dist_eq,Real.dist_eq]
  change |f x-f y|≤C*|x-y|
  exact lip_abs HC hy.1 hy.2 hx.1 hx.2

lemma ac_ae_diff {f : ℝ→ℝ} {a b : ℝ} (h : AbsolutelyContinuousOnInterval f a b) (hab : a≤b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ f t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  simpa [uIcc_of_le hab] using h.ae_differentiableAt

lemma ac_exists_diff {f : ℝ→ℝ} {a b : ℝ} (h : AbsolutelyContinuousOnInterval f a b) (hab : a<b) :
    ∃ t∈Icc a b, DifferentiableAt ℝ f t := by
  have hn : volume (Icc a b) ≠ 0 := by simp [Real.volume_Icc,hab]
  exact Measure.exists_mem_of_measure_ne_zero_of_ae hn (ac_ae_diff h hab.le)

-- The standard convexity criterion from AC is now proved, not assumed.
theorem convexFTC_proof : ConvexFTC := by
  intro f L Ord
  apply convexOn_iff_slope_mono_adjacent.mpr
  refine ⟨convex_Ioi _,fun x y z hx hz hxy hyz => ?_⟩
  have hx0 : 0<x := hx
  have hy0 := hx0.trans hxy
  have hz0 := hy0.trans hyz
  have AC1 := L.ac hx0 hy0
  have AC2 := L.ac hy0 hz0
  let E : Set ℝ := {d | ∃ t∈Icc x y, DifferentiableAt ℝ f t ∧ d=deriv f t}
  obtain ⟨u,hu,hDu⟩ := ac_exists_diff AC1 hxy
  obtain ⟨v,hv,hDv⟩ := ac_exists_diff AC2 hyz
  have E_nonempty : E.Nonempty := ⟨deriv f u,u,hu,hDu,rfl⟩
  have Hord {a b : ℝ} (ha : a∈Icc x y) (hb : b∈Icc y z)
      (hd₁ : DifferentiableAt ℝ f a) (hd₂ : DifferentiableAt ℝ f b) :
      deriv f a≤deriv f b := by
    have hab := ha.2.trans hb.1
    rcases eq_or_lt_of_le hab with rfl|h
    · rfl
    · exact Ord a b (deriv f a) (deriv f b) (hx0.trans_le ha.1) h hd₁.hasDerivAt hd₂.hasDerivAt
  have E_bdd : BddAbove E := ⟨deriv f v,fun d hd => by
    obtain ⟨t,ht,hDt,rfl⟩ := hd
    exact Hord ht hv hDt hDv⟩
  let K := sSup E
  have Hleft : ∀ᵐ t ∂volume.restrict (Icc x y), deriv f t≤K := by
    filter_upwards [ac_ae_diff AC1 hxy.le,ae_restrict_mem measurableSet_Icc] with t hd ht
    exact le_csSup E_bdd ⟨t,ht,hd,rfl⟩
  have Hright : ∀ᵐ t ∂volume.restrict (Icc y z), K≤deriv f t := by
    filter_upwards [ac_ae_diff AC2 hyz.le,ae_restrict_mem measurableSet_Icc] with t hd ht
    apply csSup_le E_nonempty
    intro d hd'
    obtain ⟨u,hu,hDu,rfl⟩ := hd'
    exact Hord hu ht hDu hd
  have HL := intervalIntegral.integral_mono_ae_restrict hxy.le AC1.intervalIntegrable_deriv
    (intervalIntegrable_const (c:=K)) Hleft
  have HR := intervalIntegral.integral_mono_ae_restrict hyz.le (intervalIntegrable_const (c:=K))
    AC2.intervalIntegrable_deriv Hright
  rw [AC1.integral_deriv_eq_sub,intervalIntegral.integral_const] at HL
  rw [AC2.integral_deriv_eq_sub,intervalIntegral.integral_const] at HR
  simp only [smul_eq_mul] at HL HR
  exact ((div_le_iff₀ (sub_pos.mpr hxy)).2 (by linarith [show (y-x)*K=K*(y-x) by ring] : f y-f x≤K*(y-x))).trans
    ((le_div_iff₀ (sub_pos.mpr hyz)).2 (by linarith [show (z-y)*K=K*(z-y) by ring] : K*(z-y)≤f z-f y))

-- The local AC recovery of a continuous derivative from all differentiability
-- points, using the actual Mathlib fundamental theorem of calculus.
theorem continuousFTC_proof : ContinuousFTC := by
  intro g h L Hc He x hx
  have Hcx := Hc.continuousAt (Ioi_mem_nhds hx)
  have HI : IntervalIntegrable h volume x x := by simp
  have HM := Hc.stronglyMeasurableAtFilter (μ:=volume) isOpen_Ioi x hx
  have Hder := intervalIntegral.integral_hasDerivAt_right HI HM Hcx
  have Hp := Hder.const_add (g x)
  have E : (fun t => g x+(∫ s in x..t, h s)) =ᶠ[𝓝 x] g := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have ht' : 0<t := ht
    have AC := L.ac hx ht'
    have HI : ∫ s in x..t, deriv g s = ∫ s in x..t, h s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [AC.ae_differentiableAt] with s hd hs
      have hs' := uIoc_subset_uIcc hs
      have hs0 : 0<s := (lt_min hx ht').trans_le hs'.1
      exact He s (deriv g s) hs0 (hd hs').hasDerivAt
    rw [←HI,AC.integral_deriv_eq_sub]
    ring
  exact Hp.congr_of_eventuallyEq E.symm
end Alsina
