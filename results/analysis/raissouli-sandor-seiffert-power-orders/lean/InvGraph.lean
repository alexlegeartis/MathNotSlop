import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
open Filter Topology
namespace Stationary
lemma graph_analytic {F : ℝ × ℝ → ℝ × ℝ} {a : ℝ} {u : ℝ → ℝ × ℝ}
    (i : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (hu : ContinuousAt u a)
    (hf : AnalyticAt ℝ F (u a))
    (hd : HasStrictFDerivAt F i.toContinuousLinearMap (u a))
    (he : AnalyticAt ℝ (F ∘ u) a) : AnalyticAt ℝ u a := by
  let R : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) := hd.toOpenPartialHomeomorph F
  have hx : u a ∈ R.source := hd.mem_toOpenPartialHomeomorph_source
  have hi : AnalyticAt ℝ R.symm (F (u a)) :=
    R.analyticAt_symm' (i := i) hx hf hd.hasFDerivAt.fderiv
  have hi' : AnalyticAt ℝ R.symm ((F ∘ u) a) := hi
  have hc : AnalyticAt ℝ (R.symm ∘ (F ∘ u)) a := hi'.comp he
  apply hc.congr
  exact hu.eventually hd.eventually_left_inverse
end Stationary
