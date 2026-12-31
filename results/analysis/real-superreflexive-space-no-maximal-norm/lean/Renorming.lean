import FullCompact

noncomputable section
namespace MaximalNorm

universe u

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An actual realization of an equivalent norm as a Banach norm on an
isomorphic copy of the space. -/
structure RenormModel (p : EqNorm V) where
  W : Type u
  [addW : NormedAddCommGroup W]
  [spaceW : NormedSpace ℝ W]
  [completeW : CompleteSpace W]
  e : V ≃L[ℝ] W
  norm_eq : ∀ x, ‖e x‖=p.val x
  hypW : RealHyp W
attribute [instance] RenormModel.addW RenormModel.spaceW RenormModel.completeW

/-- The standard change-of-norm construction, preserving the topological
linear invariants in RealHyp. This law asserts only norm realization and
hypothesis invariance, no conclusion about its isometry group. -/
def RenormLaw (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] : Prop :=
  RealHyp V → ∀ p : EqNorm V, Nonempty (RenormModel p)

variable {p : EqNorm V} (M : RenormModel p)

def conjBack (S : Op M.W) : Op V :=
  M.e.symm.toContinuousLinearMap.comp (S.comp M.e.toContinuousLinearMap)

def conjForward (T : Op V) : Op M.W :=
  M.e.toContinuousLinearMap.comp (T.comp M.e.symm.toContinuousLinearMap)

lemma conjBack_cont : Continuous (conjBack M) := by
  unfold conjBack
  fun_prop

lemma conjBack_forward (T : Op V) : conjBack M (conjForward M T) = T := by
  ext x
  simp [conjBack,conjForward]

lemma conjBack_mem (S : Op M.W) (hS : S ∈ Isometries (referenceNorm : EqNorm M.W)) :
    conjBack M S ∈ Isometries p := by
  refine ⟨M.e.symm.bijective.comp (hS.1.comp M.e.bijective),?_⟩
  intro x
  rw [← M.norm_eq,← M.norm_eq]
  change ‖M.e (M.e.symm (S (M.e x)))‖=‖M.e x‖
  rw [M.e.apply_symm_apply]
  exact hS.2 _

lemma conjForward_mem (T : Op V) (hT : T ∈ Isometries p) :
    conjForward M T ∈ Isometries (referenceNorm : EqNorm M.W) := by
  refine ⟨M.e.bijective.comp (hT.1.comp M.e.symm.bijective),?_⟩
  intro y
  obtain ⟨x,rfl⟩ := M.e.surjective y
  change ‖M.e (T (M.e.symm (M.e x)))‖=‖M.e x‖
  rw [M.e.symm_apply_apply,M.norm_eq,M.norm_eq]
  exact hT.2 x

lemma isometries_conjugacy : Isometries p = (conjBack M) '' Isometries (referenceNorm : EqNorm M.W) := by
  ext T; constructor
  · intro hT
    exact ⟨conjForward M T,conjForward_mem M T hT,conjBack_forward M T⟩
  · rintro ⟨S,hS,rfl⟩
    exact conjBack_mem M S hS

theorem all_equiv_groups_compact [CompleteSpace V] (laws : StandardLaws.{u})
    (hRenorm : RenormLaw V) (hyp : RealHyp V) (p : EqNorm V) :
    IsCompact (Isometries p) := by
  obtain ⟨M⟩ := hRenorm hyp p
  rw [isometries_conjugacy M]
  exact (reference_group_compact laws M.hypW).image (conjBack_cont M)

/-- All three assertions of the general theorem in the note, for every
equivalent norm (not just one chosen reference norm). -/
theorem real_HI_no_maximal [CompleteSpace V] (laws : StandardLaws.{u})
    (hRenorm : RenormLaw V) (hyp : RealHyp V) :
    ∀ p : EqNorm V, IsCompact (Isometries p) ∧
      (∃ r : EqNorm V, Isometries p ⊂ Isometries r) ∧ ¬IsAlmostTransitive p := by
  intro p
  have hc := all_equiv_groups_compact laws hRenorm hyp p
  exact ⟨hc,compact_not_maximal p hc hyp.infDim (laws.finiteInvariant V p hc) (laws.haar V p hc),
    compact_not_almost_transitive p hc hyp.infDim⟩

theorem no_equivalent_maximal_or_AT [CompleteSpace V] (laws : StandardLaws.{u})
    (hRenorm : RenormLaw V) (hyp : RealHyp V) :
    (¬∃ p : EqNorm V, IsMaximal p) ∧ (¬∃ p : EqNorm V, IsAlmostTransitive p) := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨_,⟨r,hr⟩,_⟩ := real_HI_no_maximal laws hRenorm hyp p
    exact hr.ne (hp r hr.subset)
  · rintro ⟨p,hp⟩
    exact (real_HI_no_maximal laws hRenorm hyp p).2.2 hp

end MaximalNorm

