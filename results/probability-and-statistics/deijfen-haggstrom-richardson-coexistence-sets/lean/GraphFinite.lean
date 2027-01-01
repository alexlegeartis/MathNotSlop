module
public import Graph
@[expose] public section
open Set Finset
namespace DH

theorem segment_code_bounds (s : Segment) : s.code.2.1≤s.stage ∧ s.code.2.2≤s.stage+1 := by
  cases s with
  | vertical n i h =>
    simp [Segment.code,Segment.stage]
    exact h.trans (active_le (n+1))
  | bridge r => simp [Segment.code,Segment.stage]; omega

theorem finite_segments_le (n : ℕ) : {s : Segment | s.stage≤n}.Finite := by
  let f : {s : Segment // s.stage≤n}→Bool×Fin (n+1)×Fin (n+2) :=
    fun s=> (s.val.code.1,⟨s.val.code.2.1,by have := (segment_code_bounds s.val).1; omega⟩,
      ⟨s.val.code.2.2,by have := (segment_code_bounds s.val).2; omega⟩)
  have hf : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    apply segment_code_injective
    have hh := congrArg (fun z : Bool×Fin (n+1)×Fin (n+2)=>(z.1,z.2.1.val,z.2.2.val)) h
    exact hh
  exact Finite.of_injective f hf

theorem finite_edges_le (L : Segment→ℕ) (n : ℕ) : {e : Edge L | e.1.stage≤n}.Finite := by
  let A : Set Segment := {s | s.stage≤n}
  letI := (finite_segments_le n).fintype
  let f : {e : Edge L // e.1.stage≤n}→(Σ s : A, Fin (L s.val)) :=
    fun e=>⟨⟨e.val.1,e.property⟩,e.val.2⟩
  have hf : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    have hh := congrArg (fun z : Σ s : A, Fin (L s.val)=> (⟨z.1.val,z.2⟩ : Edge L)) h
    exact hh
  exact Finite.of_injective f hf

theorem finite_terms_le (n : ℕ) : {t : Terminal | t.val.1≤n}.Finite := by
  let f : {t : Terminal // t.val.1≤n}→Fin (n+1)×Fin (n+1) := fun t=>
    (⟨t.val.val.1,by omega⟩,⟨t.val.val.2,by have := active_le t.val.val.1; have := t.val.property; omega⟩)
  have hf : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    apply Subtype.ext
    have hh := congrArg (fun z : Fin (n+1)×Fin (n+1)=>(z.1.val,z.2.val)) h
    exact hh
  exact Finite.of_injective f hf

theorem finite_vertices_le (L : Segment→ℕ) (n : ℕ) : {v : Vertex L | v.level≤n}.Finite := by
  let A : Set Terminal := {t | t.val.1≤n}
  let B : Set Segment := {s | s.stage≤n}
  letI := (finite_terms_le n).fintype
  letI := (finite_segments_le n).fintype
  let f : {v : Vertex L // v.level≤n}→A⊕(Σ s : B, Fin (L s.val)) := fun v=>
    match hv : v.val with
    | .inl t => .inl ⟨t,by have hh:=v.property; rw [hv] at hh; exact hh⟩
    | .inr p => .inr ⟨⟨p.val.1,by have hh:=v.property; rw [hv] at hh; change p.val.1.stage+1≤n at hh; exact (Nat.le_succ _).trans hh⟩,
        ⟨p.val.2,p.property.2⟩⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    rcases a with ⟨va,ha⟩
    rcases b with ⟨vb,hb⟩
    cases va with
    | inl a =>
      cases vb with
      | inl b =>
        simp [f] at h
        exact congrArg Sum.inl (congrArg Subtype.val h)
      | inr b => simp [f] at h
    | inr a =>
      cases vb with
      | inl b => simp [f] at h
      | inr b =>
        have hh := congrArg (fun z : A⊕(Σ s : B,Fin (L s.val)) => match z with
          | .inl t => (Sum.inl t.val : Terminal⊕(Segment×ℕ))
          | .inr q => .inr (q.1.val,q.2.val)) h
        apply congrArg Sum.inr
        apply Subtype.ext
        simpa [f] using hh
  exact Finite.of_injective f hf

noncomputable def oldEdges (L : Segment→ℕ) (n : ℕ) : Finset (Edge L) :=
  ((finite_edges_le L n).subset (by intro e h; exact Nat.le_of_lt h : {e : Edge L | e.1.stage<n} ⊆ _)).toFinset
theorem oldEdges_mem {L : Segment→ℕ} (n : ℕ) (e : Edge L) :
    e∈oldEdges L n ↔ e.1.stage<n := by simp [oldEdges]

theorem term_reach {L : Segment→ℕ} (hL : ∀ s,2≤L s) :
    ∀ n i (h : i≤active n),
      Relation.ReflTransGen (@Adj L) (.inl (mainTerm 0)) (.inl (term n i h)) := by
  have segReach (s : Segment) : ∀ k (hk : k≤L s),
      Relation.ReflTransGen (@Adj L) (.inl s.start) (point L s k hk) := by
    intro k
    induction k with
    | zero => intro hk; simpa using Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      exact (ih (Nat.le_of_lt hk)).tail ⟨⟨s,⟨k,hk⟩⟩,Or.inl ⟨rfl,rfl⟩⟩
  intro n
  induction n with
  | zero =>
    intro i hi
    have h : i=0 := by rw [active_zero] at hi; omega
    subst i
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro i hi
    let s : Segment := .vertical n i hi
    have hh := segReach s (L s) le_rfl
    rw [point_last L hL] at hh
    exact (ih (parentIndex n i) (parentIndex_le n i)).trans hh

theorem graph_reach {L : Segment→ℕ} (hL : ∀ s,2≤L s) (v : Vertex L) :
    Relation.ReflTransGen (@Adj L) (.inl (mainTerm 0)) v := by
  rcases v with t|p
  · exact term_reach hL t.val.1 t.val.2 t.property
  · let s := p.val.1
    have h : ∀ k (hk : k≤L s),Relation.ReflTransGen (@Adj L) (.inl s.start) (point L s k hk) := by
      intro k
      induction k with
      | zero => intro hk; simpa using Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk
        exact (ih (Nat.le_of_lt hk)).tail ⟨⟨s,⟨k,hk⟩⟩,Or.inl ⟨rfl,rfl⟩⟩
    have hh := h p.val.2 p.property.2.le
    rw [point_inner _ _ p.property.1 p.property.2] at hh
    exact (term_reach hL s.start.val.1 s.start.val.2 s.start.property).trans hh

#print axioms DH.finite_vertices_le
#print axioms DH.graph_reach
end DH
