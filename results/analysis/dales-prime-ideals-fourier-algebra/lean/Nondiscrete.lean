import Realization
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
open Set Topology
namespace Dales
noncomputable section
open scoped Classical
universe u
variable {Γ : Type u} [AddCommGroup Γ] [Infinite Γ]
theorem dual_nondiscrete (K : FourierKit Γ) : ¬ DiscreteTopology (Dual Γ) := by
  intro h
  letI : DiscreteTopology (Dual Γ) := h
  letI : Finite (Dual Γ) := finite_of_compact_of_discrete
  letI := Fintype.ofFinite (Dual Γ)
  have hc : FiniteDimensional ℂ C(Dual Γ,ℂ) := by
    apply FiniteDimensional.of_injective (ContinuousMap.coeFnLinearMap ℂ : C(Dual Γ,ℂ) →ₗ[ℂ] Dual Γ→ℂ)
    exact DFunLike.coe_injective
  letI := hc
  let f : (C(Dual Γ,ℂ) →L[ℂ] ℂ) →ₗ[ℂ] (C(Dual Γ,ℂ) →ₗ[ℂ] ℂ) :=
    { toFun := ContinuousLinearMap.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro x y he
    ext z
    exact DFunLike.congr_fun he z
  have hd : FiniteDimensional ℂ (C(Dual Γ,ℂ) →L[ℂ] ℂ) := FiniteDimensional.of_injective f hf
  letI := hd
  have hb : FiniteDimensional ℂ K.B := FiniteDimensional.of_injective K.R.iso.toLinearMap K.R.iso.injective
  letI := hb
  have hi : LinearIndependent ℂ K.D.single := by
    rw [linearIndependent_iff']
    intro s g he i hi
    have H : K.D.ev (synth K.D s g) i=0 := by
      change K.D.ev (∑ j ∈ s, g j • K.D.single j) i=0
      rw [he,ev_zero]
    rwa [synth_ev,if_pos hi] at H
  exact @not_finite Γ _ hi.finite
omit [Infinite Γ] in
def GrahamInput (K : FourierKit Γ) : Prop :=
  ¬ DiscreteTopology (Dual Γ) → ∃ μ : K.B, ¬IsUnit μ ∧ ∃ c : ℝ, 0<c ∧ ∀ γ, c≤‖K.D.ev μ γ‖
omit [Infinite Γ] in
theorem wp_of_graham (K : FourierKit Γ) (hG : GrahamInput K) : WPInput K := by
  intro hi
  letI : Infinite Γ := hi
  exact hG (dual_nondiscrete K)
end
end Dales
