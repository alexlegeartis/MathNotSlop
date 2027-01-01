import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
open Filter Topology
namespace Fair
theorem curve {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (M : E →L[ℝ] F) (R : F →L[ℝ] E)
    (hf : HasStrictFDerivAt f M 0) (hr : ∀ y, M (R y) = y) (v : E) (hv : M v=0) :
    ∃ γ : ℝ → E, γ 0=0 ∧ HasStrictDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 0, f (γ t)=f 0 := by
  let g := fun x => x + R (f x - f 0 - M x)
  let e := ContinuousLinearEquiv.refl ℝ E
  have g0 : g 0=0 := by simp [g]
  have hg : HasStrictFDerivAt g (e : E →L[ℝ] E) 0 := by
    have H := (hf.sub_const (f 0)).sub M.hasStrictFDerivAt
    rw [sub_self] at H
    have D := R.hasStrictFDerivAt.comp (0:E) H
    rw [ContinuousLinearMap.comp_zero] at D
    have A := (hasStrictFDerivAt_id (𝕜:=ℝ) (0:E)).add D
    rw [add_zero] at A
    exact A
  let u := hg.localInverse g e 0
  have u0 : u 0 = 0 := by
    have h : u (g 0) = 0 := hg.localInverse_apply_image
    rwa [g0] at h
  have line : HasStrictDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasStrictDerivAt_id (0:ℝ)).smul_const v
  refine ⟨fun t => u (t • v),by simpa using u0,?_,?_⟩
  · exact hg.to_localInverse.comp_hasStrictDerivAt_of_eq 0 line (by simp [g0])
  · have H : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 (g 0)) := by
      simpa only [g0,zero_smul] using line.hasDerivAt.continuousAt.tendsto
    filter_upwards [H.eventually hg.eventually_right_inverse] with t ht
    have A : g (u (t • v)) = t • v := ht
    have B := congrArg M A
    simp only [g,map_add,hr,map_smul,hv,smul_zero] at B
    apply sub_eq_zero.mp
    rw [← B]
    abel
end Fair
