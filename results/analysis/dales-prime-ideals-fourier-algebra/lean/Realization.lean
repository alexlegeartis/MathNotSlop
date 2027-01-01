import Dual
import WeakClosure
import Prime
import Regular
open Filter Topology MeasureTheory Set
namespace Dales
noncomputable section
universe u v
variable {Γ : Type u} [AddCommGroup Γ] {B : Type v}
  [NormedCommRing B] [NormedAlgebra ℂ B]
/-- The classical Fourier–Stieltjes representation, with the canonical compact character group. -/
structure Realization (D : Data Γ B) where
  iso : B ≃ₗᵢ[ℂ] (C(Dual Γ,ℂ) →L[ℂ] ℂ)
  ev_iso : ∀ b γ, D.ev b γ = coefficient Γ (iso b) γ
  A_rep : coeffA D = actualA Γ
  A_norm : ∀ b : B, ∀ f : Dual Γ→ℂ, Integrable f (haar Γ) →
      D.ev b = l1coeff Γ f → ‖b‖=∫ ψ, ‖f ψ‖ ∂haar Γ
  regular : RegularNorm D

theorem realization_B {D : Data Γ B} (R : Realization D) :
    Set.range D.ev = actualB Γ := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨R.iso b,funext fun γ => (R.ev_iso b γ).symm⟩
  · rintro ⟨L,rfl⟩
    obtain ⟨b,rfl⟩ := R.iso.surjective L
    exact ⟨b,funext fun γ => R.ev_iso b γ⟩
theorem realization_closed {D : Data Γ B} (R : Realization D) (C : ℝ) (hC : 0≤C) :
    IsClosed (coeffBall D C) := by
  have E : coeffBall D C = {a : Γ→ℂ | ∃ L : C(Dual Γ,ℂ) →L[ℂ] ℂ, ‖L‖≤C ∧ ∀ i, a i=L (char Γ i)} := by
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨R.iso b,by simpa using hb,R.ev_iso b⟩
    · rintro ⟨L,hL,h⟩
      obtain ⟨b,rfl⟩ := R.iso.surjective L
      exact ⟨b,by simpa using hL,funext fun γ => (h γ).trans (R.ev_iso b γ).symm⟩
  rw [E]
  exact (WeakClosure.compact_coeff (char Γ) hC).isClosed

/-- All the represented objects of classical abelian Fourier analysis on a discrete group.
The external existence input will be made explicit in the final binder. -/
structure FourierKit (Γ : Type u) [AddCommGroup Γ] where
  B : Type u
  [ringB : NormedCommRing B]
  [algB : NormedAlgebra ℂ B]
  [completeB : CompleteSpace B]
  D : Data Γ B
  R : Realization D
attribute [instance] FourierKit.ringB FourierKit.algB FourierKit.completeB
def FourierInput (Γ : Type u) [AddCommGroup Γ] : Prop := Nonempty (FourierKit Γ)

/-- Graham's classical Wiener–Pitt theorem on the nondiscrete compact dual of
an infinite discrete abelian group, transported by the coefficient representation. -/
def WPInput (K : FourierKit Γ) : Prop :=
  Infinite Γ → ∃ μ : K.B, ¬IsUnit μ ∧ ∃ c : ℝ, 0<c ∧ ∀ γ, c≤‖K.D.ev μ γ‖
/-- Countable abelian Følner sequence (overlap formulation). -/
def FolnerInput (Γ : Type u) [AddCommGroup Γ] : Prop :=
  Countable Γ → ∃ F : ℕ→Finset Γ, (∀ n, (F n).Nonempty) ∧
    ∀ γ, Tendsto (fun n => overlap (F n) γ) atTop (𝓝 1)
theorem realized_windows (K : FourierKit Γ) (hC : Countable Γ) (hF : FolnerInput Γ) :
    Nonempty (Windows K.D) := by
  obtain ⟨F,hF,hlim⟩ := hF hC
  exact ⟨window_of K.D F hF hlim (overlap_norm K.D K.R.regular)⟩
end
end Dales
