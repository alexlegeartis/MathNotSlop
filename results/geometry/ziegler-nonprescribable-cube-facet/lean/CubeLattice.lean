import Lattice
namespace CubeFacet
noncomputable section

def hi (j : Fin 3) : Fin 7 := ![1,2,5] j
def lo (j : Fin 3) : Fin 7 := ![3,4,6] j

lemma mask_hi (u : Bits) (j : Fin 3) : Mask u (hi j) ↔ u j=true := by
  fin_cases j <;> simp [hi,Mask]
lemma mask_lo (u : Bits) (j : Fin 3) : Mask u (lo j) ↔ u j=false := by
  fin_cases j <;> simp [lo,Mask]
lemma hi_ne0 (j : Fin 3) : hi j≠0 := by fin_cases j <;> decide
lemma lo_ne0 (j : Fin 3) : lo j≠0 := by fin_cases j <;> decide
lemma hi_inj : Function.Injective hi := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide
lemma lo_inj : Function.Injective lo := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide
lemma hi_lo (i j : Fin 3) : hi i≠lo j := by
  fin_cases i <;> fin_cases j <;> decide

lemma facet_index (i : Fin 7) : i=0 ∨ (∃ j, i=hi j) ∨ ∃ j,i=lo j := by
  rcases fin7_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨0,rfl⟩)
  · exact Or.inr (Or.inl ⟨1,rfl⟩)
  · exact Or.inr (Or.inr ⟨0,rfl⟩)
  · exact Or.inr (Or.inr ⟨1,rfl⟩)
  · exact Or.inr (Or.inl ⟨2,rfl⟩)
  · exact Or.inr (Or.inr ⟨2,rfl⟩)

def bitCell (s : Finset (Fin 7)) : Set Bits := {u | ∀ i∈s, Mask u i}
def patternCell (p : Fin 3→Option Bool) : Set Bits :=
  {u | ∀ j v,p j=some v→u j=v}
def CubeFaces (S : Set Bits) : Prop := S=∅ ∨ ∃ p, S=patternCell p

lemma bitCell_constraints (u : Bits) (s : Finset (Fin 7)) :
    u∈bitCell s ↔ (∀ j, hi j∈s→u j=true) ∧ (∀ j,lo j∈s→u j=false) := by
  constructor
  · intro h
    exact ⟨fun j hj=>(mask_hi u j).mp (h _ hj),fun j hj=>(mask_lo u j).mp (h _ hj)⟩
  · intro h i hi'
    rcases facet_index i with rfl|⟨j,rfl⟩|⟨j,rfl⟩
    · exact Or.inl rfl
    · exact (mask_hi u j).mpr (h.1 j hi')
    · exact (mask_lo u j).mpr (h.2 j hi')

lemma bitCell_pattern (s : Finset (Fin 7)) : CubeFaces (bitCell s) := by
  classical
  by_cases h : ∃ j, hi j∈s ∧ lo j∈s
  · obtain ⟨j,hj,hj'⟩ := h
    left
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have hc := (bitCell_constraints u s).mp hu
    exact (by decide : true≠false) ((hc.1 j hj).symm.trans (hc.2 j hj'))
  · right
    let p : Fin 3→Option Bool := fun j=>if hi j∈s then some true else if lo j∈s then some false else none
    refine ⟨p,?_⟩
    ext u
    rw [bitCell_constraints]
    constructor
    · intro hu j v hv
      change (if hi j∈s then some true else if lo j∈s then some false else none)=some v at hv
      by_cases hj : hi j∈s
      · simp [hj] at hv; subst v; exact hu.1 j hj
      · by_cases hj' : lo j∈s
        · simp [hj,hj'] at hv; subst v; exact hu.2 j hj'
        · simp [hj,hj'] at hv
    · intro hu
      refine ⟨fun j hj=>?_,fun j hj=>?_⟩
      · exact hu j true (by simp [p,hj])
      · have hj' : hi j∉s := fun he=>h ⟨j,he,hj⟩
        exact hu j false (by simp [p,hj,hj'])

lemma pattern_as_cell (p : Fin 3→Option Bool) :
    ∃ s : Finset (Fin 7), 0∈s ∧ bitCell s=patternCell p := by
  classical
  let s : Finset (Fin 7) := Finset.univ.filter fun i =>
    i=0 ∨ (∃ j,i=hi j ∧ p j=some true) ∨ ∃ j,i=lo j ∧ p j=some false
  have hh (j : Fin 3) : hi j∈s ↔ p j=some true := by
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro (h|⟨k,hk,hp⟩|⟨k,hk,hp⟩)
      · exact (hi_ne0 j h).elim
      · simpa [hi_inj hk] using hp
      · exact (hi_lo j k hk).elim
    · intro h; exact Or.inr (Or.inl ⟨j,rfl,h⟩)
  have hl (j : Fin 3) : lo j∈s ↔ p j=some false := by
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro (h|⟨k,hk,hp⟩|⟨k,hk,hp⟩)
      · exact (lo_ne0 j h).elim
      · exact (hi_lo k j hk.symm).elim
      · simpa [lo_inj hk] using hp
    · intro h; exact Or.inr (Or.inr ⟨j,rfl,h⟩)
  refine ⟨s,by simp [s],?_⟩
  ext u
  rw [bitCell_constraints]
  constructor
  · intro h j v hv
    cases v
    · exact h.2 j ((hl j).mpr hv)
    · exact h.1 j ((hh j).mpr hv)
  · intro h
    exact ⟨fun j hj=>h j true ((hh j).mp hj),fun j hj=>h j false ((hl j).mp hj)⟩

def FFace (G : Set V) : Prop :=
  (G=∅ ∨ Exposed A₀ b₀ G) ∧ G⊆FaceAt A₀ b₀ 0

def traceBits (G : Set V) : Set Bits := {u | corner u∈G}

lemma trace_cell (s : Finset (Fin 7)) : traceBits (Cell A₀ b₀ s)=bitCell s := by
  ext u
  constructor
  · intro h i hi'
    exact (corner_active u i).mp (h.2 hi')
  · intro h
    exact ⟨(corner_mem u).1,fun i hi'=>(corner_active u i).mpr (h i hi')⟩

lemma trace_cube (G : Set V) (hG : FFace G) : CubeFaces (traceBits G) := by
  rcases hG.1 with rfl|h
  · left; rfl
  · by_cases hne : G.Nonempty
    · obtain ⟨s,rfl⟩ := exposed_cell h hne
      rw [trace_cell]
      exact bitCell_pattern s
    · have he : G=∅ := Set.not_nonempty_iff_eq_empty.mp hne
      left; rw [he]; rfl

lemma cube_trace (S : Set Bits) (hS : CubeFaces S) : ∃ G, FFace G ∧ traceBits G=S := by
  rcases hS with rfl|⟨p,rfl⟩
  · exact ⟨∅,⟨Or.inl rfl,Set.empty_subset _⟩,rfl⟩
  · obtain ⟨s,hs,he⟩ := pattern_as_cell p
    refine ⟨Cell A₀ b₀ s,⟨Or.inr (cell_exposed _ _ _),?_⟩,?_⟩
    · intro x hx
      exact ⟨hx.1,mem_active.mp (hx.2 hs)⟩
    · rw [trace_cell,he]

lemma trace_order {F G : Set V} (hF : FFace F) (hG : FFace G) :
    F⊆G ↔ traceBits F⊆traceBits G := by
  constructor
  · exact fun h u hu=>h hu
  · intro h
    rcases hF.1 with rfl|hF'
    · exact Set.empty_subset _
    rcases hG.1 with rfl|hG'
    · rw [exposed_hull P_bounded hF']
      apply convexHull_min _ (convex_empty : Convex ℝ (∅ : Set V))
      intro x hx
      obtain ⟨u,hu⟩ := F_all_corners hx.1 (hF.2 hx.2)
      have hh : u∈traceBits F := by change corner u∈F; rw [hu]; exact hx.2
      exact False.elim (h hh)
    · apply (exposed_le_iff P_bounded hF' hG').mpr
      intro x hv hx
      obtain ⟨u,rfl⟩ := F_all_corners hv (hF.2 hx)
      exact h hx

-- The interval of all faces below F is order-isomorphic to the ordinary
-- cube pattern lattice (including the empty face).  Every fixed binary
-- coordinate specifies one of the opposite square faces.
def cube_face_lattice :
    {G : Set V // FFace G} ≃o {S : Set Bits // CubeFaces S} := by
  let f : {G : Set V // FFace G} → {S : Set Bits // CubeFaces S} :=
    fun G => ⟨traceBits G.val,trace_cube _ G.property⟩
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    have he' : traceBits x.val=traceBits y.val := congrArg Subtype.val he
    exact Set.Subset.antisymm ((trace_order x.property y.property).mpr he'.le)
      ((trace_order y.property x.property).mpr he'.ge)
  have hsurj : Function.Surjective f := by
    intro S
    obtain ⟨G,hG,h⟩ := cube_trace S.val S.property
    exact ⟨⟨G,hG⟩,Subtype.ext h⟩
  exact {Equiv.ofBijective f ⟨hinj,hsurj⟩ with
    map_rel_iff' := fun {x y} => (trace_order x.property y.property).symm}

end
end CubeFacet
