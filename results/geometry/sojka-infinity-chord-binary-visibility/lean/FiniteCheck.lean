import Rules
open Set
namespace SOJ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {P Q : Type*} [Finite P] [Finite Q]
variable {D : Data E P Q} {A : Samples D} {S : Set E} {B : Mand S} {H : Set E}

noncomputable def usedVars (F : Finset (Bad A B H)) : Finset (Var P Q) := by
  classical
  exact F.image (fun k=>ruleVar1 k.val.1) ∪ F.image (fun k=>ruleVar2 k.val.1)

theorem used_first {F : Finset (Bad A B H)} {k : Bad A B H} (hk : k∈F) :
    ruleVar1 k.val.1 ∈ usedVars F := by
  classical
  unfold usedVars
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨k,hk,rfl⟩))

theorem used_second {F : Finset (Bad A B H)} {k : Bad A B H} (hk : k∈F) :
    ruleVar2 k.val.1 ∈ usedVars F := by
  classical
  unfold usedVars
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨k,hk,rfl⟩))

/-- Each finite subsystem needs only finitely many Boolean values. No
decidability of the arbitrary geometric input is assumed. -/
theorem finite_clause_restrict (F : Finset (Bad A B H)) :
    (∃ σ : Var P Q → Bool, ∀ k∈F, ClauseSat σ k) ↔
    ∃ τ : (↥(usedVars F)) → Bool, ∀ (k : Bad A B H) (hk : k∈F),
      τ ⟨ruleVar1 k.val.1,used_first hk⟩ = !k.val.2.1 ∨
      τ ⟨ruleVar2 k.val.1,used_second hk⟩ = !k.val.2.2 := by
  classical
  constructor
  · rintro ⟨σ,hσ⟩
    exact ⟨fun i=>σ i.val,fun k hk=>hσ k hk⟩
  · rintro ⟨τ,hτ⟩
    let σ : Var P Q→Bool := fun v=>if hv : v∈usedVars F then τ ⟨v,hv⟩ else false
    refine ⟨σ,?_⟩
    intro k hk
    simpa [ClauseSat,σ,used_first hk,used_second hk] using hτ k hk

theorem finite_clause_check_space (F : Finset (Bad A B H)) :
    Finite ((↥(usedVars F)) → Bool) := inferInstance

end SOJ
