import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open Set Topology MeasureTheory TopologicalSpace
namespace Dales
noncomputable section
universe u
abbrev Dual (Γ : Type u) [AddCommGroup Γ] := AddChar Γ Circle
variable (Γ : Type u) [AddCommGroup Γ]
instance dualTop : TopologicalSpace (Dual Γ) := TopologicalSpace.induced (fun ψ : Dual Γ => (ψ : Γ → Circle)) inferInstance
theorem dual_embedding : IsEmbedding (fun ψ : Dual Γ => (ψ : Γ → Circle)) :=
  ⟨⟨rfl⟩,DFunLike.coe_injective⟩
theorem dual_closed_range : IsClosed (Set.range (fun ψ : Dual Γ => (ψ : Γ → Circle))) := by
  have E : Set.range (fun ψ : Dual Γ => (ψ : Γ → Circle)) =
      {f : Γ→Circle | f 0=1} ∩ ⋂ a : Γ, ⋂ b : Γ, {f : Γ→Circle | f (a+b)=f a*f b} := by
    ext f; constructor
    · rintro ⟨ψ,rfl⟩
      simp only [mem_inter_iff,mem_setOf_eq,mem_iInter]
      exact ⟨ψ.map_zero_eq_one,ψ.map_add_eq_mul⟩
    · intro h
      simp only [mem_inter_iff,mem_setOf_eq,mem_iInter] at h
      exact ⟨⟨f,h.1,h.2⟩,rfl⟩
  rw [E]
  refine (isClosed_eq (continuous_apply 0) continuous_const).inter (isClosed_iInter fun a => isClosed_iInter fun b => ?_)
  exact isClosed_eq (continuous_apply (a+b)) ((continuous_apply a).mul (continuous_apply b))
theorem dual_closed_embedding : IsClosedEmbedding (fun ψ : Dual Γ => (ψ : Γ → Circle)) :=
  ⟨dual_embedding Γ,dual_closed_range Γ⟩
instance : CompactSpace (Dual Γ) := (dual_closed_embedding Γ).compactSpace
instance : T2Space (Dual Γ) := (dual_embedding Γ).t2Space
theorem eval_continuous (γ : Γ) : Continuous (fun ψ : Dual Γ => ψ γ) :=
  (continuous_apply γ).comp (dual_embedding Γ).continuous
instance : ContinuousMul (Dual Γ) := by
  constructor
  apply continuous_induced_rng.2
  apply continuous_pi
  intro γ
  change Continuous (fun p : Dual Γ × Dual Γ => p.1 γ*p.2 γ)
  exact ((eval_continuous Γ γ).comp continuous_fst).mul ((eval_continuous Γ γ).comp continuous_snd)
instance : ContinuousInv (Dual Γ) := by
  constructor
  apply continuous_induced_rng.2
  apply continuous_pi
  intro γ
  change Continuous (fun ψ : Dual Γ => ψ (-γ))
  exact eval_continuous Γ (-γ)
instance : IsTopologicalGroup (Dual Γ) := ⟨⟩
instance : MeasurableSpace (Dual Γ) := borel (Dual Γ)
instance : BorelSpace (Dual Γ) := ⟨rfl⟩
noncomputable def haar : Measure (Dual Γ) := Measure.haarMeasure (⊤ : PositiveCompacts (Dual Γ))
instance : IsProbabilityMeasure (haar Γ) where
  measure_univ := by
    unfold haar
    exact Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts (Dual Γ)))
noncomputable def char (γ : Γ) : C(Dual Γ,ℂ) :=
  ⟨fun ψ => (ψ (-γ):ℂ),continuous_subtype_val.comp (eval_continuous Γ (-γ))⟩
theorem char_apply (γ : Γ) (ψ : Dual Γ) : char Γ γ ψ=(ψ (-γ):ℂ) := rfl
theorem char_norm_apply (γ : Γ) (ψ : Dual Γ) : ‖char Γ γ ψ‖=1 := Circle.norm_coe _
theorem char_zero : char Γ (0:Γ)=1 := by ext ψ; simp [char_apply]
theorem char_add (a b : Γ) : char Γ (a+b)=char Γ a*char Γ b := by
  ext ψ; simp only [char_apply,neg_add,AddChar.map_add_eq_mul,Circle.coe_mul,ContinuousMap.mul_apply]
theorem char_neg (γ : Γ) (ψ : Dual Γ) : char Γ (-γ) ψ=star (char Γ γ ψ) := by
  simp only [char_apply,neg_neg]
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  simp
noncomputable def coefficient (μ : C(Dual Γ,ℂ) →L[ℂ] ℂ) (γ : Γ) : ℂ := μ (char Γ γ)
noncomputable def l1coeff (f : Dual Γ→ℂ) (γ : Γ) : ℂ := ∫ ψ, f ψ * char Γ γ ψ ∂haar Γ
def actualB : Set (Γ→ℂ) := Set.range (coefficient Γ)
def actualA : Set (Γ→ℂ) := {a | ∃ f : Dual Γ→ℂ, Integrable f (haar Γ) ∧ a=l1coeff Γ f}
end
end Dales
