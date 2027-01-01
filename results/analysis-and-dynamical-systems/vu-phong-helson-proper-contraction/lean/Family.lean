import Dual
import Weak
import Attain
import RefTransfer
import DualStrict
import BidualStrict
import Spec
open Filter Topology Set NormedSpace
namespace Helson
noncomputable section
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
structure GroupData (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℂ Z] where
  U : ℤ → Z →L[ℂ] Z
  zero : ∀ x, U 0 x=x
  add : ∀ n m x, U n (U m x)=U (n+m) x
  L : ℝ
  Lpos : 0<L
  upper : ∀ n x, ‖U n x‖≤L*‖x‖
  lower : ∀ n x, L⁻¹*‖x‖≤‖U n x‖
  strict : ∀ x, x≠0 → ‖U 1 x‖<‖x‖
  ref : Reflexive Z
  weak : ∀ x (F : Z →L[ℂ] ℂ), Tendsto (fun n : ℤ=> F (U n x)) cofinite (𝓝 0)
variable (G : GroupData Z)
abbrev A (n : ℤ) := dual (G.U n)
lemma A_zero (f : StrongDual ℂ Z) : A G 0 f=f := by
  apply ContinuousLinearMap.ext; intro z
  change f (G.U 0 z)=f z
  rw [G.zero]
lemma A_add (n m : ℤ) (f : StrongDual ℂ Z) : A G n (A G m f)=A G (n+m) f := by
  apply ContinuousLinearMap.ext; intro z
  change f (G.U m (G.U n z))=f (G.U (n+m) z)
  rw [G.add,add_comm]
lemma A_upper (n : ℤ) (f : StrongDual ℂ Z) : ‖A G n f‖≤G.L*‖f‖ := dual_bound _ G.Lpos.le (G.upper n) f
lemma A_lower (n : ℤ) (f : StrongDual ℂ Z) : G.L⁻¹*‖f‖≤‖A G n f‖ := by
  have h := A_upper G (-n) (A G n f)
  rw [A_add,neg_add_cancel,A_zero] at h
  rw [← div_eq_inv_mul,div_le_iff₀ G.Lpos]
  simpa only [mul_comm] using h
lemma A_strict (f : StrongDual ℂ Z) (hf : f≠0) : ‖A G 1 f‖<‖f‖ := HelsonAux.dual_strict _ G.strict (fun g hg=>HelsonAux.attain_reflexive G.ref g hg) f hf
lemma AA_ident (n : ℤ) (z : Z) : dual (A G n) (inclusionInDoubleDual ℂ Z z) = inclusionInDoubleDual ℂ Z (G.U n z) := by
  apply ContinuousLinearMap.ext; intro f; rfl
lemma AA_strict (F : StrongDual ℂ (StrongDual ℂ Z)) (hF : F≠0) : ‖dual (A G 1) F‖<‖F‖ :=
  HelsonAux.bidual_strict G.ref _ G.strict _ (fun F f=>rfl) F hF
lemma AA_lower (n : ℤ) (F : StrongDual ℂ (StrongDual ℂ Z)) : G.L⁻¹*‖F‖≤‖dual (A G n) F‖ := by
  obtain ⟨z,rfl⟩:=G.ref F
  rw [AA_ident]
  change G.L⁻¹*‖inclusionInDoubleDualLi ℂ z‖≤‖inclusionInDoubleDualLi ℂ (G.U n z)‖
  rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
  exact G.lower n z
lemma A_weak (f : StrongDual ℂ Z) (F : StrongDual ℂ (StrongDual ℂ Z)) : Tendsto (fun n : ℤ=>F (A G n f)) cofinite (𝓝 0) := by
  obtain ⟨z,rfl⟩:=G.ref F
  change Tendsto (fun n : ℤ=>f (G.U n z)) cofinite (𝓝 0)
  exact G.weak z f
lemma AA_weak (F : StrongDual ℂ (StrongDual ℂ Z)) (H : StrongDual ℂ (StrongDual ℂ (StrongDual ℂ Z))) : Tendsto (fun n : ℤ=>H (dual (A G n) F)) cofinite (𝓝 0) := by
  obtain ⟨f,rfl⟩:=HelsonAux.ref_dual G.ref H
  change Tendsto (fun n : ℤ=>F (A G n f)) cofinite (𝓝 0)
  exact A_weak G f F
lemma A_spec : spectrum ℂ (A G 1) ⊆ spectrum ℂ (G.U 1) := HelsonAux.spec_dual (G.U 1) (A G 1) (fun f=>rfl)
end
end Helson
