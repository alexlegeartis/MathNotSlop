import Family
import Bounds
open Set
namespace Honey
noncomputable section
theorem coordinates_exist (rank : RankInput) {ε : ℝ} (hε : 0<ε) :
    ∃ (p : Assignment) (P : ℝ),
      (∀ v, len (physical (p v)-physical (cast v)) < ε) ∧
      (∀ c, area (polygon p c)=3*s) ∧
      (∀ c, perimeter (polygon p c)=P) ∧
      (∀ c d : Cell, c≠d → ∀ σ : Fin 6 ≃ Fin 6, dihedral σ →
        ∃ k, len (side (polygon p c) k)≠len (side (polygon p d) (σ k))) := by
  let ρ := ε/2
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  obtain ⟨t,ht,htρ,⟨R⟩⟩ := rank ρ hρ
  obtain ⟨mark,U,γ,hU,hcurve,hmark,hlocal⟩ := localFamily R hρ
  obtain ⟨num,hin⟩ := exists_injective_nat Anchor
  obtain ⟨par,hpar,sep⟩ := Fair.global_separation
    (fun i k x => edgeLen t (γ x) i k) mark dihedral U hU hmark hlocal num hin
  let W : Anchor → Move := fun a => γ (par a)
  have hc : ∀ a, constraint t (W a)=constraint t 0 := fun a => (hcurve _ (hpar a)).1
  have hW : ∀ a, ‖W a‖<ρ := fun a => (hcurve _ (hpar a)).2
  refine ⟨globalRaw t W,perimeter (basePoly t 0),?_,global_area t W hc,global_perimeter t W hc,?_⟩
  · intro v
    have H := physical_bound hρ ht.le htρ W hW v
    dsimp [ρ] at H; linarith
  · exact global_separated t W sep
end
end Honey
