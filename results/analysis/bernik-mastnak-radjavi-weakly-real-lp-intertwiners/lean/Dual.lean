import Base
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace BMR
open Complex
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
    [IsScalarTower ℝ ℂ X]

/-- Every point outside a closed real subspace is detected by the imaginary
part of a bounded complex functional which is real on the subspace. -/
lemma detects {R : Submodule ℝ X} (hc : IsClosed (R : Set X)) {x : X} (hx : x∉R) :
    ∃ f ∈ realDual R, (f x).im ≠ 0 := by
  obtain ⟨f,u,hbound,hsep⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    R.convex hc hx
  have hu : 0 < u := by simpa using hbound 0 R.zero_mem
  have hz : ∀ r∈R, (f r).re=0 := by
    intro r hr
    by_contra hne
    let a : ℝ := (u+1)/(f r).re
    have H := hbound (a • r) (R.smul_mem a hr)
    change (f (a • r)).re < u at H
    rw [real_smul_complex,map_smul,smul_eq_mul,Complex.mul_re] at H
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at H
    have He : a*(f r).re=u+1 := div_mul_cancel₀ _ hne
    linarith
  refine ⟨I • f,?_,?_⟩
  · intro r hr
    simpa [ContinuousLinearMap.smul_apply,smul_eq_mul,Complex.mul_im] using hz r hr
  · have H : 0 < (f x).re := hu.trans hsep
    simpa [ContinuousLinearMap.smul_apply,smul_eq_mul,Complex.mul_im] using H.ne'

lemma dual_exact {R : Submodule ℝ X} (hc : IsClosed (R : Set X)) (x : X) :
    x∈R ↔ ∀ f ∈ realDual R, (f x).im=0 := by
  constructor
  · intro hx f hf
    exact hf x hx
  · intro H
    by_contra hx
    obtain ⟨f,hf,hn⟩ := detects hc hx
    exact hn (H f hf)

lemma dual_separates {R : Submodule ℝ X} (hc : IsClosed (R : Set X))
    (hs : Separating R) {x : X} (hx : x≠0) :
    ∃ f ∈ realDual R, f x≠0 := by
  by_contra! H
  have hr : x∈R := (dual_exact hc x).mpr fun f hf => by simp [H f hf]
  have hi : I • x∈R := (dual_exact hc (I • x)).mpr fun f hf => by simp [map_smul,H f hf]
  exact hx (hs x hr hi)
end
end BMR
