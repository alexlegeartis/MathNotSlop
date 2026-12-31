import Base
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecialFunctions.Exp
open Set Function
namespace Tabor
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def expFunctional (K : Set X) (l : X→L[ℝ]ℝ) : C(K,ℝ) :=
  ⟨fun x=>Real.exp (l x.val),Real.continuous_exp.comp (l.continuous.comp continuous_subtype_val)⟩

theorem expFunctional_mul (K : Set X) (l m : X→L[ℝ]ℝ) :
  expFunctional K l * expFunctional K m=expFunctional K (l+m) := by
  ext x
  change Real.exp (l x.val)*Real.exp (m x.val)=Real.exp (l x.val+m x.val)
  rw [Real.exp_add]

theorem expFunctional_zero (K : Set X) : expFunctional K (0:X→L[ℝ]ℝ)=1 := by
  ext x
  simp [expFunctional]

def expSet (K : Set X) : Set C(K,ℝ) := range (expFunctional K)

def expSpan (K : Set X) : Submodule ℝ C(K,ℝ) := Submodule.span ℝ (expSet K)

theorem expSpan_one (K : Set X) : (1:C(K,ℝ))∈expSpan K := by
  rw [←expFunctional_zero K]
  exact Submodule.subset_span ⟨_,rfl⟩

theorem expSpan_mul (K : Set X) (f g : C(K,ℝ)) (hf : f∈expSpan K) (hg : g∈expSpan K) :
  f*g∈expSpan K := by
  change f∈Submodule.span ℝ (expSet K) at hf
  change g∈Submodule.span ℝ (expSet K) at hg
  induction hf,hg using Submodule.span_induction₂ with
  | mem_mem f g hf hg =>
    obtain ⟨l,rfl⟩:=hf
    obtain ⟨m,rfl⟩:=hg
    rw [expFunctional_mul]
    exact Submodule.subset_span ⟨_,rfl⟩
  | zero_left => simp [expSpan]
  | zero_right => simp [expSpan]
  | add_left x y z hx hy hz h1 h2 => rw [add_mul]; exact (expSpan K).add_mem h1 h2
  | add_right x y z hx hy hz h1 h2 => rw [mul_add]; exact (expSpan K).add_mem h1 h2
  | smul_left r x y hx hy h => rw [smul_mul_assoc]; exact (expSpan K).smul_mem r h
  | smul_right r x y hx hy h => rw [mul_smul_comm]; exact (expSpan K).smul_mem r h

def expAlgebra (K : Set X) : Subalgebra ℝ C(K,ℝ) :=
  (expSpan K).toSubalgebra (expSpan_one K) (expSpan_mul K)

theorem expAlgebra_separates (K : Set X) : (expAlgebra K).SeparatesPoints := by
  intro x y hxy
  obtain ⟨l,hl⟩:=SeparatingDual.exists_separating_of_ne (R:=ℝ) (Subtype.val_injective.ne hxy)
  refine ⟨expFunctional K l,?_,?_⟩
  · refine ⟨expFunctional K l,?_,rfl⟩
    change expFunctional K l∈Submodule.span ℝ (expSet K)
    exact Submodule.subset_span ⟨l,rfl⟩
  · exact fun he=>hl (Real.exp_injective he)

theorem expSpan_dense (K : Set X) [CompactSpace K] : closure (expSpan K : Set C(K,ℝ))=univ := by
  have H:=ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints (expAlgebra K) (expAlgebra_separates K)
  change ((expAlgebra K).topologicalClosure : Set C(K,ℝ))=univ
  rw [H]
  rfl

/-- A closed cone which contains both signs of every exponential of a
continuous scalar functional is all of C(K). -/
theorem cone_of_exp {K : Set X} [CompactSpace K] {F : Set C(K,ℝ)} (hF : ClosedCone F)
    (hplus : ∀ l, expFunctional K l∈F) (hminus : ∀ l,-expFunctional K l∈F) : F=univ := by
  let P : Submodule ℝ C(K,ℝ) := {
    carrier:={f | f∈F ∧ -f∈F}
    zero_mem':=⟨hF.zero_mem,by simpa using hF.zero_mem⟩
    add_mem':=by
      intro f g hf hg
      exact ⟨hF.add_mem hf.1 hg.1,by rw [neg_add]; exact hF.add_mem hf.2 hg.2⟩
    smul_mem':=by
      intro r f hf
      change r•f∈F ∧ -(r•f)∈F
      change f∈F ∧ -f∈F at hf
      by_cases hr:0≤r
      · exact ⟨hF.smul_mem hr hf.1,by rw [←smul_neg]; exact hF.smul_mem hr hf.2⟩
      · have hr' : 0≤-r:=by linarith
        have H:=hF.smul_mem hr' hf.2
        have J:=hF.smul_mem hr' hf.1
        rw [neg_smul,smul_neg,neg_neg] at H
        exact ⟨H,by simpa [neg_smul] using J⟩ }
  have hs : expSpan K≤P := Submodule.span_le.mpr (by rintro _ ⟨l,rfl⟩; exact ⟨hplus l,hminus l⟩)
  have hsub : (expSpan K : Set C(K,ℝ))⊆F := fun f hf=>(hs hf).1
  have hc:=closure_minimal hsub hF.closed
  rw [expSpan_dense K] at hc
  exact Set.eq_univ_of_univ_subset hc

end
end Tabor
