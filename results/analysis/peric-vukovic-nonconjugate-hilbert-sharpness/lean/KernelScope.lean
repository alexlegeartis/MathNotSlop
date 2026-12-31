import Original
namespace PV
open MeasureTheory MeasureTheory.Measure Set Filter Real
open scoped ENNReal NNReal
local instance : SFinite posVol := by unfold posVol; infer_instance

theorem section_zero_ae_iterated {K : Kernel} {s : ℝ} (hk : Homogeneous s K)
    (hz : K 1 =ᵐ[posVol] 0) : ∀ᵐ x ∂posVol, ∀ᵐ y ∂posVol, K x y=0 := by
  filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioi] with x hx
  change 0<x at hx
  have ht := (measurePreserving_add_left (volume : Measure ℝ) (-Real.log x)).quasiMeasurePreserving
  have hcomp := exp_qmp.comp (ht.comp log_qmp)
  have he := hcomp.ae_eq hz
  filter_upwards [he,ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioi] with y hy hypos
  change 0<y at hypos
  change K 1 (Real.exp (-Real.log x+Real.log y)) = 0 at hy
  have heq : Real.exp (-Real.log x+Real.log y)=y/x := by
    rw [Real.exp_add,Real.exp_neg,Real.exp_log hx,Real.exp_log hypos]
    ring
  rw [heq] at hy
  have hh := hk x 1 (y/x) hx (by norm_num) (div_pos hypos hx)
  rw [mul_one,show x*(y/x)=y by field_simp [hx.ne'],hy,mul_zero] at hh
  exact hh

theorem section_zero_ae_prod {K : Kernel} {s : ℝ} (hk : Homogeneous s K)
    (hm : AEMeasurable (Function.uncurry K) (posVol.prod posVol))
    (hz : K 1 =ᵐ[posVol] 0) :
    Function.uncurry K =ᵐ[posVol.prod posVol] 0 := by
  let k := hm.mk (Function.uncurry K)
  have hm' : Measurable k := hm.measurable_mk
  have h0 := section_zero_ae_iterated hk hz
  have h1 := ae_ae_of_ae_prod hm.ae_eq_mk
  have h2 : ∀ᵐ x ∂posVol, ∀ᵐ y ∂posVol, k (x,y) = 0 := by
    filter_upwards [h0,h1] with x hx hx'
    filter_upwards [hx,hx'] with y hy hy'
    exact hy'.symm.trans hy
  have h3 := (ae_prod_iff_ae_ae (p:=fun z => k z = 0)
     (measurableSet_eq_fun hm' measurable_const)).2 h2
  exact hm.ae_eq_mk.trans h3

theorem kernelOK_from_original {K : Kernel} {s : ℝ}
    (hk : Homogeneous s K) (hm : AEMeasurable (Function.uncurry K) (posVol.prod posVol))
    (hs : AEMeasurable (K 1) posVol)
    (hn : ¬ (Function.uncurry K =ᵐ[posVol.prod posVol] 0))
    (hf : ∀ a : ℝ, 1-s<a → a<1 → moment K a ≠ ∞) : KernelOK s K :=
  ⟨hk,hs,fun hz => hn (section_zero_ae_prod hk hm hz),hf⟩

end PV
