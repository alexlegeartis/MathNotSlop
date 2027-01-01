import RidgeUnique
open scoped BigOperators
namespace Winter
noncomputable section

def liftOld {V : Type} [DecidableEq V] (S K : Finset V) : Finset (Option ↥S) := by
  classical
  exact
    Finset.univ.filter (fun i => match i with | none => False | some i => i.1 ∈ K)

theorem mem_liftOld {V : Type} [DecidableEq V] {S K : Finset V} (i : ↥S) :
    some i ∈ liftOld S K ↔ i.1 ∈ K := by simp [liftOld]
theorem none_not_liftOld {V : Type} [DecidableEq V] {S K : Finset V} :
    (none : Option ↥S) ∉ liftOld S K := by simp [liftOld]

def BBAugFace {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Pt d) (vis : Finset V → Prop) (S : Finset V)
    (U : Finset (Option ↥S)) : Prop :=
  U=Finset.univ ∨
    ∃ K : Finset V, Face p K ∧ K ⊆ S ∧
      ((∃ H, Facet p H ∧ ¬ vis H ∧ K ⊆ H ∧ U=liftOld S K) ∨
       (∃ H₁ H₂, Facet p H₁ ∧ vis H₁ ∧ K ⊆ H₁ ∧
         Facet p H₂ ∧ ¬ vis H₂ ∧ K ⊆ H₂ ∧ U=insert none (liftOld S K)))

/-- The strict, dimension-preserving form of the classical beneath-beyond
    theorem (Preparata--Shamos, Computational Geometry, 1985, Th3.15 p137;
    McMullen--Shephard, Convex Polytopes and the Upper Bound Conjecture, 1971,
    p113). The whole face is included separately. There is no on-plane case. -/
def BeneathBeyondSourceInput : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Pt d) (a : Pt d) (vis : Finset V → Prop) (S : Finset V),
    IsPoly p → (∃ F, Ridge p F) → AffineMember p a →
    (∃ H, Facet p H ∧ vis H) →
    StrictVisibility p a vis → S=keep p vis →
    let P := @extendPts V d S p a
    IsPoly P ∧ 3 ≤ Fintype.card (Option ↥S) ∧
      ∀ U, Face P U ↔ BBAugFace p vis S U

theorem augFace_same {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    {p : V → Pt d} {q : V → Pt e} (h : SameFaces p q)
    (vis : Finset V → Prop) (S : Finset V) (U : Finset (Option ↥S)) :
    BBAugFace p vis S U ↔ BBAugFace q vis S U := by
  constructor <;> intro ha
  · rcases ha with hu | ⟨K,hK,hS,hO|hN⟩
    · exact Or.inl hu
    · obtain ⟨H,hH,hv,hKH,hU⟩ := hO
      exact Or.inr ⟨K,(h K).mp hK,hS,Or.inl ⟨H,(facet_iff h H).mp hH,hv,hKH,hU⟩⟩
    · obtain ⟨H₁,H₂,h₁,hv₁,hK₁,h₂,hv₂,hK₂,hU⟩ := hN
      exact Or.inr ⟨K,(h K).mp hK,hS,Or.inr
        ⟨H₁,H₂,(facet_iff h H₁).mp h₁,hv₁,hK₁,(facet_iff h H₂).mp h₂,hv₂,hK₂,hU⟩⟩
  · rcases ha with hu | ⟨K,hK,hS,hO|hN⟩
    · exact Or.inl hu
    · obtain ⟨H,hH,hv,hKH,hU⟩ := hO
      exact Or.inr ⟨K,(h K).mpr hK,hS,Or.inl ⟨H,(facet_iff h H).mpr hH,hv,hKH,hU⟩⟩
    · obtain ⟨H₁,H₂,h₁,hv₁,hK₁,h₂,hv₂,hK₂,hU⟩ := hN
      exact Or.inr ⟨K,(h K).mpr hK,hS,Or.inr
        ⟨H₁,H₂,(facet_iff h H₁).mpr h₁,hv₁,hK₁,(facet_iff h H₂).mpr h₂,hv₂,hK₂,hU⟩⟩

theorem lift_pair {V : Type} [DecidableEq V] {S K : Finset V}
    (hS : K ⊆ S) (i j : ↥S) (h : {some i,some j}=liftOld S K) :
    K={i.1,j.1} := by
  ext k
  constructor
  · intro hk
    have hh : some (⟨k,hS hk⟩ : ↥S) ∈ ({some i,some j} : Finset (Option ↥S)) := by
      rw [h]; exact (mem_liftOld _).mpr hk
    simp at hh
    rcases hh with hh | hh
    · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val hh))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg Subtype.val hh)))
  · intro hk
    simp at hk
    rcases hk with rfl | rfl
    · exact (mem_liftOld i).mp (h ▸ Finset.mem_insert_self _ _)
    · exact (mem_liftOld j).mp (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

theorem pair_proper {I : Type} [Fintype I] [DecidableEq I]
    (h : 3 ≤ Fintype.card I) (i j : I) (hne : i ≠ j) : ({i,j} : Finset I) ≠ Finset.univ := by
  intro hh
  have hc := congrArg Finset.card hh
  simp [hne] at hc
  omega

theorem edge_symm {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {p : V → Pt d} {i j : V} (h : Edge p i j) : Edge p j i :=
  ⟨h.1.symm,by simpa [Finset.pair_comm] using h.2⟩

theorem beneath_beyond_adapter (src : BeneathBeyondSourceInput) : BeneathBeyondInput := by
  intro V _ _ d e p q a b vis hp hq hf hr hpa hqb hv hvp hvq
  classical
  let S := keep p vis
  let P := @extendPts V d S p a
  let Q := @extendPts V e S q b
  have hrq : ∃ F, Ridge q F := by
    obtain ⟨F,hF⟩ := hr
    exact ⟨F,(ridge_iff hf F).mp hF⟩
  have hv' : ∃ H, Facet q H ∧ vis H := by
    obtain ⟨H,hH,hvH⟩ := hv
    exact ⟨H,(facet_iff hf H).mp hH,hvH⟩
  obtain ⟨hP,hcard,hFP⟩ := src p a vis S hp hr hpa hv hvp rfl
  obtain ⟨hQ,_,hFQ⟩ := src q b vis S hq hrq hqb hv' hvq (keep_same hf vis)
  change IsPoly P ∧ IsPoly Q ∧ SameFaces P Q ∧
    (∀ i j : ↥S, Edge Q (some i) (some j) → Edge q i.1 j.1) ∧
    (∀ i : ↥S, (Edge Q none (some i) ∨ Edge Q (some i) none) →
        ∃ H, Facet q H ∧ vis H ∧ i.1 ∈ H)
  refine ⟨hP,hQ,fun U => (hFP U).trans ((augFace_same hf vis S U).trans (hFQ U).symm),?_,?_⟩
  · intro i j he
    have hne : i.1 ≠ j.1 := fun hh => he.1 (congrArg some (Subtype.ext hh))
    refine ⟨hne,?_⟩
    have hF := (hFQ _).mp he.2
    have hproper := pair_proper hcard (some i) (some j) he.1
    rcases hF with h | ⟨K,hK,hS,hO|hN⟩
    · exact False.elim (hproper h)
    · obtain ⟨H,hH,hv,hKH,hU⟩ := hO
      rwa [lift_pair hS i j hU] at hK
    · obtain ⟨H₁,H₂,h₁,hv₁,hK₁,h₂,hv₂,hK₂,hU⟩ := hN
      have hh : (none : Option ↥S) ∈ ({some i,some j} : Finset (Option ↥S)) := by rw [hU]; simp
      simp at hh
  · intro i he
    have he' : Edge Q none (some i) := he.elim id edge_symm
    have hF := (hFQ _).mp he'.2
    have hproper := pair_proper hcard none (some i) he'.1
    rcases hF with h | ⟨K,hK,hS,hO|hN⟩
    · exact False.elim (hproper h)
    · obtain ⟨H,hH,hv,hKH,hU⟩ := hO
      exact False.elim (none_not_liftOld (hU ▸ Finset.mem_insert_self _ _))
    · obtain ⟨H₁,H₂,h₁,hv₁,hK₁,h₂,hv₂,hK₂,hU⟩ := hN
      have hh : some i ∈ insert none (liftOld S K) := hU ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hiK : i.1 ∈ K := by simpa [mem_liftOld] using hh
      exact ⟨H₁,h₁,hv₁,hK₁ hiK⟩
end
end Winter
