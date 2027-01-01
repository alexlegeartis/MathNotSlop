import Endpoint
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Steinwart
noncomputable section
variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Bounded Lᵖ vectors form an honest subspace. -/
def boundedSpace : Submodule ℝ (Lp ℝ p ν) where
  carrier := {f | MemLp f ∞ ν}
  zero_mem' := by
    exact (memLp_congr_ae (Lp.coeFn_zero ℝ p ν)).2 MemLp.zero
  add_mem' {f g} hf hg := by
    exact (memLp_congr_ae (Lp.coeFn_add f g)).2 (hf.add hg)
  smul_mem' c f hf := by
    exact (memLp_congr_ae (Lp.coeFn_smul c f)).2 (hf.const_smul c)

theorem span_le_bounded : Submodule.span ℝ (Densities ν p) ≤ boundedSpace ν p :=
  Submodule.span_le.2 (fun _ hf => hf.2.2)

theorem coe_nonnegative (f : Lp ℝ p ν) (hf : 0 ≤ f) : ∀ᵐ x ∂ν, 0 ≤ f x := by
  filter_upwards [(Lp.coeFn_nonneg f).2 hf] with x hx
  exact hx

theorem bounded_pos_cone (f : Lp ℝ p ν) (hf : f ∈ boundedSpace ν p) (h0 : 0 ≤ f) :
    f ∈ Cone (Densities ν p) := by
  let c := ∫ x, f x ∂ν
  have hf0 := coe_nonnegative ν p f h0
  have hc : 0 ≤ c := integral_nonneg_of_ae hf0
  by_cases hcz : c = 0
  · have hzero := (integral_eq_zero_iff_of_nonneg_ae hf0 (dens_integrable ν p f)).1 hcz
    have hzero' : f = 0 := by
      apply Lp.ext
      exact hzero.trans (Lp.coeFn_zero ℝ p ν).symm
    let d := densIndicator ν p univ MeasurableSet.univ
    have hd : d ∈ Densities ν p :=
      densIndicator_mem ν p univ MeasurableSet.univ (by simp)
    exact ⟨d,hd,0,le_rfl,by rw [hzero',zero_smul]⟩
  · let d := c⁻¹ • f
    have hdc : ∀ᵐ x ∂ν, d x = c⁻¹ * f x := by
      filter_upwards [Lp.coeFn_smul c⁻¹ f] with x hx
      exact hx
    have hd : d ∈ Densities ν p := by
      refine ⟨?_,?_,?_⟩
      · filter_upwards [hdc,hf0] with x hx hy
        rw [hx]
        exact mul_nonneg (inv_nonneg.mpr hc) hy
      · rw [integral_congr_ae hdc,integral_const_mul]
        change c⁻¹*c=1
        exact inv_mul_cancel₀ hcz
      · exact (boundedSpace ν p).smul_mem _ hf
    exact ⟨d,hd,c,hc,by simp [d,smul_smul,hcz]⟩

theorem pos_bounded {f : Lp ℝ p ν} (hf : f ∈ boundedSpace ν p) :
    part ν p f ∈ boundedSpace ν p := by
  change MemLp f ∞ ν at hf
  change MemLp (part ν p f) ∞ ν
  exact (memLp_congr_ae (part_ae ν p f)).2 (hf.sup MemLp.zero)

theorem pos_sub_neg (f : Lp ℝ p ν) : f = part ν p f - part ν p (-f) := by
  apply Lp.ext
  filter_upwards [part_ae ν p f,part_ae ν p (-f),Lp.coeFn_neg f,
    Lp.coeFn_sub (part ν p f) (part ν p (-f))] with x hp hn hneg hsub
  rw [hsub,Pi.sub_apply,hp,hn,hneg]
  change f x = max (f x) 0 - max (-f x) 0
  by_cases h : 0 ≤ f x
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · have hh := le_of_not_ge h
    rw [max_eq_right hh,max_eq_left (neg_nonneg.mpr hh),zero_sub,neg_neg]

theorem norm_pos_le (f : Lp ℝ p ν) : ‖part ν p f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [part_ae ν p f] with x hx
  rw [hx,Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (norm_nonneg _)

theorem cone_bound_dense_domain : ConeBound (Densities ν p) 2 := by
  intro f hf
  have hf' := span_le_bounded ν p hf
  have hfn : -f ∈ boundedSpace ν p := (boundedSpace ν p).neg_mem hf'
  refine ⟨part ν p f,bounded_pos_cone ν p _ (pos_bounded ν p hf') (part_nonneg ν p _),
     part ν p (-f),bounded_pos_cone ν p _ (pos_bounded ν p hfn) (part_nonneg ν p _),
     pos_sub_neg ν p f,?_⟩
  have hp := norm_pos_le ν p f
  have hn := norm_pos_le ν p (-f)
  rw [norm_neg] at hn
  linarith

theorem cone_subset_span {f : Lp ℝ p ν} (hf : f ∈ Cone (Densities ν p)) :
    f ∈ Submodule.span ℝ (Densities ν p) := by
  obtain ⟨b,hb,c,hc,rfl⟩ := hf
  exact Submodule.smul_mem _ _ (Submodule.subset_span hb)

/-- Exact equality H=L∞ on the stated density domain (in Lᵖ classes). -/
theorem span_eq_bounded : Submodule.span ℝ (Densities ν p) = boundedSpace ν p := by
  apply le_antisymm (span_le_bounded ν p)
  intro f hf
  have hfn : -f ∈ boundedSpace ν p := (boundedSpace ν p).neg_mem hf
  have hu := cone_subset_span ν p (bounded_pos_cone ν p _ (pos_bounded ν p hf) (part_nonneg ν p _))
  have hv := cone_subset_span ν p (bounded_pos_cone ν p _ (pos_bounded ν p hfn) (part_nonneg ν p _))
  have h := Submodule.sub_mem _ hu hv
  rwa [← pos_sub_neg ν p f] at h

theorem bounded_dense (hp : p ≠ ∞) : Dense (boundedSpace ν p : Set (Lp ℝ p ν)) := by
  apply (Lp.simpleFunc.dense (E := ℝ) (μ := ν) (p := p) hp).mono
  intro f hf
  let F : Lp.simpleFunc ℝ p ν := ⟨f,hf⟩
  let g := Lp.simpleFunc.toSimpleFunc F
  have heq : ⇑g =ᵐ[ν] f := Lp.simpleFunc.toSimpleFunc_eq_toFun F
  obtain ⟨M,hM⟩ := (g.finite_range.image (fun x : ℝ => ‖x‖)).bddAbove
  have hg : MemLp g ∞ ν := by
    apply memLp_top_of_bound g.aestronglyMeasurable M
    exact Eventually.of_forall (fun x => hM (mem_image_of_mem _ (mem_range_self x)))
  exact (memLp_congr_ae heq).1 hg

theorem span_dense (hp : p ≠ ∞) : Dense (Submodule.span ℝ (Densities ν p) : Set (Lp ℝ p ν)) := by
  rw [span_eq_bounded]
  exact bounded_dense ν p hp

end
end Steinwart
