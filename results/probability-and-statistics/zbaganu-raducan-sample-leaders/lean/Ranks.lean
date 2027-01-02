import TypeLaw
open MeasureTheory Set Filter LeadersScalar
namespace ZR
noncomputable section
abbrev Obs := Fin 3 × ℝ
variable {n : ℕ}
def radii (v : Fin n → Obs) (j : Fin 3) := {r : ℝ | ∃ i, v i = (j,r)}
def relabel (σ : Equiv.Perm (Fin 3)) (v : Fin n → Obs) := fun i => (σ (v i).1,(v i).2)
lemma radii_label (σ : Equiv.Perm (Fin 3)) (v : Fin n → Obs) (j : Fin 3) :
    radii (relabel σ v) j = radii v (σ.symm j) := by
  ext r
  simp only [radii,mem_setOf_eq,relabel,Prod.mk.injEq,Equiv.apply_eq_iff_eq_symm_apply]
  exact exists_congr fun i => by rw [Prod.ext_iff]
lemma seg_range (v : Fin n → Obs) : range (point ∘ v) =
    sample (radii v 0) (radii v 1) (radii v 2) := by
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,r,e⟩ : ∃ j r, v i = (j,r) := ⟨(v i).1,(v i).2,rfl⟩
    change point (v i) ∈ _
    rw [e]
    fin_cases j
    · exact Or.inl (Or.inl ⟨r,⟨i,e⟩,rfl⟩)
    · exact Or.inl (Or.inr ⟨r,⟨i,e⟩,rfl⟩)
    · exact Or.inr ⟨r,⟨i,e⟩,rfl⟩
  · rintro ((⟨r,⟨i,e⟩,rfl⟩|⟨r,⟨i,e⟩,rfl⟩)|⟨r,⟨i,e⟩,rfl⟩)
    all_goals exact ⟨i,by rw [Function.comp_apply,e]; rfl⟩
lemma rank_spec (v : Fin n → Obs) (bd : ∀ i, (v i).2 ≤ 1/4)
    (r : Fin 3 → ℝ) (hr : ∀ j, IsLeast (radii v j) (r j)) (σ : Equiv.Perm (Fin 3)) :
    ((point ∘ relabel σ v ∈ G pairOrder n) ↔ r (σ.symm 0) ≤ r (σ.symm 2)) ∧
    ((point ∘ relabel σ v ∈ L pairOrder n) ↔ r (σ.symm 1) ≤ r (σ.symm 2)) := by
  let w := point ∘ relabel σ v
  have hu (j : Fin 3) : ∀ x ∈ radii v j, x ≤ 1/4 := by
    rintro x ⟨i,e⟩
    simpa [e] using bd i
  have h := segment_extrema (hr (σ.symm 0)) (hr (σ.symm 1)) (hr (σ.symm 2))
    (hu _) (hu _) (hu _)
  rw [← radii_label σ v 0,← radii_label σ v 1,← radii_label σ v 2,← seg_range] at h
  rw [← h.1,← h.2]
  constructor
  · constructor
    · intro hw
      obtain ⟨i,hi⟩ := mem_iUnion.mp hw
      exact ⟨w i,⟨i,rfl⟩,by rintro _ ⟨j,rfl⟩; exact hi j⟩
    · rintro ⟨_,⟨i,rfl⟩,hi⟩
      exact mem_iUnion.mpr ⟨i,fun j => hi (mem_range_self j)⟩
  · constructor
    · intro hw
      obtain ⟨i,hi⟩ := mem_iUnion.mp hw
      exact ⟨w i,⟨i,rfl⟩,by rintro _ ⟨j,rfl⟩; exact hi j⟩
    · rintro ⟨_,⟨i,rfl⟩,hi⟩
      exact mem_iUnion.mpr ⟨i,fun j => hi (mem_range_self j)⟩
end
end ZR
