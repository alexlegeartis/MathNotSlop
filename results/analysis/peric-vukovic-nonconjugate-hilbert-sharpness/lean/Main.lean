import OriginalScope
import Operator
import Positive
import RealRep
import Endpoint
namespace PV
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology

theorem L_pos_finite {K : Kernel} {p q s A1 A2 : ℝ} (hk : OriginalKernel s K)
    (hp : Params p q s A1 A2) : 0 < L p q A2 K ∧ L p q A2 K ≠ ∞ := by
  obtain ⟨hg,hn⟩ := hk.ok.good_h hp
  unfold L
  rw [← h_norm_eq hp.1 hp.2.1 hp.2.2.1]
  exact ⟨pos_iff_ne_zero.mpr hn,hg.2⟩

-- Exact negative answer to Perić–Vuković 2009, p.536, inequality (28):
-- an explicit universally smaller bound works for the actual weighted
-- bilinear form on every finite-norm pair; the true least constant is B.
theorem peric_vukovic (Y : SharpYoungTheorem)
    {K : Kernel} {p q s A1 A2 : ℝ} (hk : OriginalKernel s K) (hp : Params p q s A1 A2) :
    originalBest p q s A1 A2 K ≤ ENNReal.ofReal (factor p q)*L p q A2 K ∧
    ENNReal.ofReal (factor p q)*L p q A2 K < L p q A2 K ∧
    (∀ f g, AEMeasurable f posVol → AEMeasurable g posVol →
      normX p q s A1 A2 f ≠ ∞ → normY p q s A1 A2 g ≠ ∞ →
      bilinear K (lam p q) f g ≤ ENNReal.ofReal (factor p q)*L p q A2 K *
        normX p q s A1 A2 f * normY p q s A1 A2 g) := by
  obtain ⟨h1,h2⟩ := exact_sharp_bound Y hk.ok hp
  refine ⟨h1,h2,?_⟩
  intro f g hf hg hfn hgn
  have hh := original_global_bound hk.1 hp hf hg hfn hgn
  apply hh.trans
  gcongr

-- Same sharp constant and an attained maximum in the fixed-kernel class
-- for both original inequalities (28) and (29), and fixed-kernel equality.
theorem fixed_kernel_result (Y : SharpYoungTheorem) (KS : ConvolutionTheorem)
    {K : Kernel} {p q s A1 A2 : ℝ} (hk : OriginalKernel s K) (hp : Params p q s A1 A2) :
    0 < originalBest p q s A1 A2 K ∧
    (originalBest p q s A1 A2 K = ENNReal.ofReal (factor p q)*L p q A2 K ↔
      Gaussian (fun t => (K 1 (Real.exp t)*e ((1-alpha q A2)*t))^(lam p q))) ∧
    (∃ f g, XUnit p q s A1 A2 f ∧ YUnit p q s A1 A2 g ∧
       bilinear K (lam p q) f g = originalBest p q s A1 A2 K) ∧
    (∀ f, AEMeasurable f posVol → normX p q s A1 A2 f ≠ ∞ →
      normOutput p q s A1 A2 (weightedOp K (lam p q) f) ≤ originalBest p q s A1 A2 K * normX p q s A1 A2 f) ∧
    (∃ f, XUnit p q s A1 A2 f ∧
       normOutput p q s A1 A2 (weightedOp K (lam p q) f) = originalBest p q s A1 A2 K) := by
  have he := fixed_equality Y KS hk.ok hp
  have hfun : h K (lam p q) (alpha q A2) =
      (fun t => (K 1 (Real.exp t)*e ((1-alpha q A2)*t))^(lam p q)) :=
    funext (h_literal_formula K (lam_range hp.1 hp.2.1 hp.2.2.1).1)
  rw [hfun] at he
  exact ⟨originalBest_pos KS hk.ok hp, he, fixed_attained KS hk.ok hp,
    fun f hf hn => original_operator_bound KS hk.ok hp hf hn, original_operator_attained KS hk.ok hp⟩

-- Universal sharpness over the source class, even imposing symmetry.
theorem no_smaller_uniform_factor (Y : SharpYoungTheorem) (KS : ConvolutionTheorem)
    {p q s A1 A2 : ℝ} (hp : Params p q s A1 A2) {c : ℝ≥0∞}
    (hc : c < ENNReal.ofReal (factor p q)) :
    ∃ K : Kernel, OriginalKernel s K ∧ (∀ x y, K x y=K y x) ∧
      c * L p q A2 K < originalBest p q s A1 A2 K := by
  obtain ⟨K,hK,hs,he⟩ := symmetric_full_source Y KS hp
  have hl := L_pos_finite hK hp
  exact ⟨K,hK,hs,he ▸ ENNReal.mul_lt_mul_left hl.1.ne' hl.2 hc⟩

-- Exact special sum-kernel question: K(x,y)=(x+y)^−s for x,y>0.
theorem sum_kernel_result (Y : SharpYoungTheorem) (KS : ConvolutionTheorem)
    {p q s A1 A2 : ℝ} (hp : Params p q s A1 A2) :
    OriginalKernel s (sumK s) ∧
    (∀ x y, 0<x → 0<y → sumK s x y=powE (x+y) (-s)) ∧
    originalBest p q s A1 A2 (sumK s) < ENNReal.ofReal (factor p q)*L p q A2 (sumK s) ∧
    ENNReal.ofReal (factor p q)*L p q A2 (sumK s) < L p q A2 (sumK s) := by
  have hk := sumK_original hp.2.2.2.1
  exact ⟨hk,fun _ _ hx hy => sumK_formula _ hx hy,sum_kernel_strict Y KS hp,
    (exact_sharp_bound Y hk.ok hp).2⟩

end PV

#print PV.SharpYoungTheorem
#print PV.ConvolutionTheorem
#print PV.Params
#print PV.OriginalKernel
#print PV.bilinear
#print PV.normX
#print PV.normY
#print PV.normOutput
#print PV.originalBest
#print axioms PV.factor_strict
#print axioms PV.original_reduction
#print axioms PV.realRep_memLp
#print axioms PV.peric_vukovic
#print axioms PV.fixed_kernel_result
#print axioms PV.symmetric_full_source
#print axioms PV.no_smaller_uniform_factor
#print axioms PV.sum_kernel_result
#print axioms PV.conjugate_endpoint
