import Statements
import DualSep
import Mathlib.Analysis.Normed.Algebra.Spectrum
open Filter Topology Set NormedSpace TopologicalSpace MeasureTheory
namespace Helson
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [SeparableSpace Z]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma assemble (G : GroupData Z) (hne : ∃ y : Z, y≠0) (E : Set ℂ) (hE : isHelson E) (V : Y →L[ℂ] Y) (e : Y ≃L[ℂ] Z) (he : ∀ y, G.U 1 (e y)=e (V y)) (hsub : spectrum ℂ V⊆E) (N : HelsonNull) : Nonempty Counterexample := by
  have hsub' : spectrum ℂ (A G 1) ⊆ E := (A_spec G).trans ((HelsonAux.spec_transfer V (G.U 1) e he).trans hsub)
  have hcl : IsClosed (spectrum ℂ (A G 1)) := spectrum.isClosed (𝕜:=ℂ) (A G 1)
  have hs := helson_subset hE hcl hsub'
  letI : SeparableSpace (StrongDual ℂ Z) := HelsonAux.dual_sep G.ref
  obtain ⟨y,hy⟩:=hne
  obtain ⟨f,hf⟩ := SeparatingDual.exists_separating_of_ne (R:=ℂ) hy
  have hf0 : f≠0 := by intro h; rw [h] at hf; exact hf rfl
  have hinf : ¬FiniteDimensional ℂ (StrongDual ℂ Z) := no_finite (fun n=>A G n f) ⟨G.L*‖f‖,fun n=>A_upper G n f⟩
    (A_weak G f) (mul_pos (inv_pos.mpr G.Lpos) (norm_pos_iff.mpr hf0)) (fun n=>A_lower G n f)
  exact ⟨{X:=StrongDual ℂ Z,reflexive:=HelsonAux.ref_dual G.ref,infinite:=hinf,nonzero:=⟨f,hf0⟩,A:=A G,zero:=A_zero G,add:=A_add G,strict:=A_strict G,adjstrict:=AA_strict G,boundedBelow:=⟨G.L⁻¹,inv_pos.mpr G.Lpos,A_lower G,AA_lower G⟩,weak:=A_weak G,adjweak:=AA_weak G,helson:=hs,null:=N _ hs}⟩
end
end Helson
