import WindowsOf
import Dual
open scoped Classical
open Finset
namespace Dales
variable {Γ : Type*} [AddCommGroup Γ] {B : Type*}
  [NormedCommRing B] [NormedAlgebra ℂ B]

/-- Eymard (1.19)-(1.20), instantiated on finite regular autocorrelations.
Here the translate is by -γ, itself a representation since Γ is abelian. -/
def RegularNorm (D : Data Γ B) : Prop :=
  ∀ (u : B) (s : Finset Γ) (v : Γ → ℂ) (r : ℝ), 0 ≤ r →
    (∀ x ∉ s, v x = 0) →
    (∀ γ, D.ev u γ = (r:ℂ) * ∑ x ∈ s, star (v x) * v (x+γ)) →
    ‖u‖ = ‖D.ev u 0‖

theorem overlap_norm (D : Data Γ B) (hr : RegularNorm D) (s : Finset Γ)
    (hs : s.Nonempty) :
    ‖synth D (diffs s) (fun γ => ((s.filter (fun x => x+γ ∈ s)).card : ℂ)/s.card)‖ ≤ 1 := by
  let v : Γ → ℂ := fun x => if x ∈ s then 1 else 0
  let u := synth D (diffs s) (fun γ => ((s.filter (fun x => x+γ ∈ s)).card : ℂ)/s.card)
  have he (γ : Γ) : D.ev u γ = ((s.filter (fun x => x+γ ∈ s)).card : ℂ)/s.card := by
    unfold u
    rw [synth_ev]
    split
    · rfl
    · rename_i h
      simpa only [overlap,Complex.ofReal_zero,Complex.ofReal_div,Complex.ofReal_natCast]
        using congrArg Complex.ofReal (overlap_zero s γ h).symm
  have heq : ‖u‖ = ‖D.ev u 0‖ := by
    apply hr u s v ((s.card:ℝ)⁻¹) (by positivity)
    · intro x hx; simp [v,hx]
    intro γ
    have H : (∑ x ∈ s, star (v x) * v (x+γ)) =
        ∑ x ∈ s, if x+γ ∈ s then (1:ℂ) else 0 := by
      apply sum_congr rfl
      intro x hx; simp [v,hx]
    rw [he,H,← Finset.sum_filter,Complex.ofReal_inv,Complex.ofReal_natCast]
    simp [div_eq_mul_inv,mul_comm]
  change ‖u‖ ≤ 1
  rw [heq,he]
  have hp : (s.card:ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  simp [hp]

/-- Eymard (3.21) and restriction of unitary coefficients. -/
structure SubgroupInputs (Γ : Type*) [AddCommGroup Γ] : Prop where
  restrictA : ∀ (H : AddSubgroup Γ) (f : Γ → ℂ), f ∈ actualA Γ →
    (fun x : H => f x.val) ∈ actualA H
  restrictB : ∀ (H : AddSubgroup Γ) (f : Γ → ℂ), f ∈ actualB Γ →
    (fun x : H => f x.val) ∈ actualB H
  extendA : ∀ (H : AddSubgroup Γ) (f : H → ℂ), f ∈ actualA H →
    (fun x : Γ => if h : x ∈ H then f ⟨x,h⟩ else 0) ∈ actualA Γ
end Dales
