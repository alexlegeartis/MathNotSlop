import KernelScope
import SumKernel
namespace PV
open MeasureTheory MeasureTheory.Measure Set Filter Real
open scoped ENNReal NNReal
local instance : SFinite posVol := by unfold posVol; infer_instance

-- The exact source kernel assumptions (full 2-dimensional nonzero a.e.,
-- measurable positive-domain kernel, all stated moments finite).
def OriginalKernel (s : ℝ) (K : Kernel) : Prop :=
  Homogeneous s K ∧ AEMeasurable (K 1) posVol ∧
  AEMeasurable (Function.uncurry K) (posVol.prod posVol) ∧
  ¬ (Function.uncurry K =ᵐ[posVol.prod posVol] 0) ∧
  ∀ a : ℝ, 1-s<a → a<1 → moment K a ≠ ∞

theorem OriginalKernel.ok {s : ℝ} {K : Kernel} (hk : OriginalKernel s K) : KernelOK s K := by
  rcases hk with ⟨hh,hs,hm,hn,hf⟩
  exact kernelOK_from_original hh hm hs hn hf

theorem posVol_prod_nonzero_univ : (posVol.prod posVol) Set.univ ≠ 0 := by
  rw [← Set.univ_prod_univ, Measure.prod_prod]
  exact mul_ne_zero posVol_nonzero_univ posVol_nonzero_univ

theorem prod_not_ae_zero_of_pointwise {K : Kernel} (hk : ∀ x y, K x y ≠ 0) :
    ¬ (Function.uncurry K =ᵐ[posVol.prod posVol] 0) := by
  intro hz
  have hh : ∀ᵐ z ∂posVol.prod posVol, False := hz.mono (fun z hz => hk z.1 z.2 hz)
  apply posVol_prod_nonzero_univ
  simpa using ae_iff.mp hh

theorem gaussK_original {s l a : ℝ} (hl : 0<l) (ha : 0<a) :
    OriginalKernel s (gaussK s l a) := by
  have hk := gaussK_OK s l a hl ha
  refine ⟨hk.1,hk.2.1,?_ ,prod_not_ae_zero_of_pointwise (fun x y => e_ne_zero _),hk.2.2.2⟩
  apply Measurable.aemeasurable
  unfold Function.uncurry gaussK
  apply e_measurable.comp
  fun_prop

theorem sumK_original {s : ℝ} (hs : 0<s) : OriginalKernel s (sumK s) := by
  have hk := sumK_OK hs
  refine ⟨hk.1,hk.2.1,?_ ,prod_not_ae_zero_of_pointwise (fun x y => e_ne_zero _),hk.2.2.2⟩
  apply Measurable.aemeasurable
  unfold Function.uncurry sumK
  apply e_measurable.comp
  fun_prop

theorem h_literal_formula (K : Kernel) {l d : ℝ} (hl : 0<l) (t : ℝ) :
    h K l d t = (K 1 (Real.exp t)*e ((1-d)*t))^l := by
  unfold h
  rw [ENNReal.mul_rpow_of_nonneg _ _ hl.le,e_rpow]
  congr 2
  ring

theorem symmetric_full_source (Y : SharpYoungTheorem) (KS : ConvolutionTheorem)
    {p q s A1 A2 : ℝ} (hp : Params p q s A1 A2) :
    ∃ K : Kernel, OriginalKernel s K ∧ (∀ x y, K x y=K y x) ∧
      originalBest p q s A1 A2 K = ENNReal.ofReal (factor p q) * L p q A2 K := by
  have hl := (lam_range hp.1 hp.2.1 hp.2.2.1).1
  let K := gaussK s (lam p q) 1
  have hk : OriginalKernel s K := gaussK_original hl (by norm_num)
  refine ⟨K,hk,gaussK_symmetric _ _ _,?_⟩
  exact (fixed_equality Y KS hk.ok hp).mpr (gaussK_gaussian s (lam p q) 1 (alpha q A2) hl (by norm_num))

end PV
