import Triangle
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Set
namespace Czedli

variable {A B : Type*}

def relAdj (R : A → B → Prop) : Sum A B → Sum A B → Prop
  | Sum.inl a, Sum.inr b => R a b
  | Sum.inr b, Sum.inl a => R a b
  | _,_ => False

def ofRelation (R : A → B → Prop) : Graph (Sum A B) where
  color := Sum.elim (fun _ => false) (fun _ => true)
  adj := relAdj R
  symm := by intro a b h; cases a <;> cases b <;> exact h
  flip := by intro a b h; cases a <;> cases b <;> simp_all [relAdj]

@[simp] lemma color_inl (R : A → B → Prop) (a : A) : (ofRelation R).color (.inl a) = false := rfl
@[simp] lemma color_inr (R : A → B → Prop) (b : B) : (ofRelation R).color (.inr b) = true := rfl
@[simp] lemma adj_inl_inr (R : A → B → Prop) (a : A) (b : B) :
    (ofRelation R).adj (.inl a) (.inr b) ↔ R a b := Iff.rfl
@[simp] lemma adj_inr_inl (R : A → B → Prop) (a : A) (b : B) :
    (ofRelation R).adj (.inr b) (.inl a) ↔ R a b := Iff.rfl
@[simp] lemma not_adj_inl (R : A → B → Prop) (a a' : A) :
    ¬ (ofRelation R).adj (.inl a) (.inl a') := id
@[simp] lemma not_adj_inr (R : A → B → Prop) (b b' : B) :
    ¬ (ofRelation R).adj (.inr b) (.inr b') := id

def RelSubdirect (R : A → B → Prop) : Prop :=
  (∀ a : A, ∃ b : B, R a b) ∧ (∀ b : B, ∃ a : A, R a b)

lemma ofRelation_subdirect (R : A → B → Prop) (hs : RelSubdirect R) :
    (ofRelation R).Subdirect := by
  intro v
  cases v with
  | inl a =>
    obtain ⟨b,h⟩ := hs.1 a
    exact ⟨Sum.inr b,h⟩
  | inr b =>
    obtain ⟨a,h⟩ := hs.2 b
    exact ⟨Sum.inl a,h⟩

/-- Uniform row/column cardinalities in the source's two actual types. -/
def RelUniform [Fintype A] [Fintype B] (R : A → B → Prop) : Prop :=
  (∀ a a' : A, cardSet {b : B | R a b} = cardSet {b : B | R a' b}) ∧
  (∀ b b' : B, cardSet {a : A | R a b} = cardSet {a : A | R a b'})

def inlEmb : A ↪ Sum A B := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩
def inrEmb : B ↪ Sum A B := ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩

lemma degree_inl [Fintype A] [Fintype B] (R : A → B → Prop) (a : A) :
    (ofRelation R).degree (.inl a) = cardSet {b : B | R a b} := by
  classical
  have he : fs ((ofRelation R).neigh (Sum.inl a)) =
      (fs {b : B | R a b}).map inrEmb := by
    ext v
    cases v <;> simp [Graph.neigh,inrEmb]
    rename_i b
    change R a b ↔ ∃ b' : B, R a b' ∧ (Sum.inr b' : Sum A B) = Sum.inr b
    simp
  simp [Graph.degree,cardSet,he]

lemma degree_inr [Fintype A] [Fintype B] (R : A → B → Prop) (b : B) :
    (ofRelation R).degree (.inr b) = cardSet {a : A | R a b} := by
  classical
  have he : fs ((ofRelation R).neigh (Sum.inr b)) =
      (fs {a : A | R a b}).map inlEmb := by
    ext v
    cases v <;> simp [Graph.neigh,inlEmb]
    rename_i a
    change R a b ↔ ∃ a' : A, R a' b ∧ (Sum.inl a' : Sum A B) = Sum.inl a
    simp
  simp [Graph.degree,cardSet,he]

lemma ofRelation_uniform [Fintype A] [Fintype B] (R : A → B → Prop) (h : RelUniform R) :
    (ofRelation R).Uniform := by
  intro x y he
  cases x <;> cases y <;> simp_all [degree_inl,degree_inr,RelUniform] <;> first | exact h.1 _ _ | exact h.2 _ _

/-- Literal two-side block decomposition: each color has nonempty
pieces on both sides of the partition, and every edge is diagonal. -/
def RelDecomposable (R : A → B → Prop) : Prop :=
  ∃ (SA : Set A) (SB : Set B),
    SA.Nonempty ∧ SAᶜ.Nonempty ∧ SB.Nonempty ∧ SBᶜ.Nonempty ∧
      ∀ a b, R a b → (a ∈ SA ↔ b ∈ SB)

lemma ofRelation_decomposable (R : A → B → Prop) :
    (ofRelation R).Decomposable ↔ RelDecomposable R := by
  constructor
  · rintro ⟨S,hS,hT,hE⟩
    let SA : Set A := {a | Sum.inl a ∈ S}
    let SB : Set B := {b | Sum.inr b ∈ S}
    refine ⟨SA,SB,?_,?_,?_,?_,?_⟩
    · obtain ⟨x,hx,hc⟩ := hS false
      cases x with
      | inl a => exact ⟨a,hx⟩
      | inr b => simp at hc
    · obtain ⟨x,hx,hc⟩ := hT false
      cases x with
      | inl a => exact ⟨a,hx⟩
      | inr b => simp at hc
    · obtain ⟨x,hx,hc⟩ := hS true
      cases x with
      | inl a => simp at hc
      | inr b => exact ⟨b,hx⟩
    · obtain ⟨x,hx,hc⟩ := hT true
      cases x with
      | inl a => simp at hc
      | inr b => exact ⟨b,hx⟩
    · intro a b h
      exact hE (Sum.inl a) (Sum.inr b) h
  · rintro ⟨SA,SB,hSA,hTA,hSB,hTB,hE⟩
    let S : Set (Sum A B) := {x | match x with
      | Sum.inl a => a ∈ SA
      | Sum.inr b => b ∈ SB}
    refine ⟨S,?_,?_,?_⟩
    · intro c
      cases c with
      | false =>
        obtain ⟨a,ha⟩ := hSA
        exact ⟨Sum.inl a,ha,rfl⟩
      | true =>
        obtain ⟨b,hb⟩ := hSB
        exact ⟨Sum.inr b,hb,rfl⟩
    · intro c
      cases c with
      | false =>
        obtain ⟨a,ha⟩ := hTA
        exact ⟨Sum.inl a,ha,rfl⟩
      | true =>
        obtain ⟨b,hb⟩ := hTB
        exact ⟨Sum.inr b,hb,rfl⟩
    · intro x y hxy
      cases x with
      | inl a =>
        cases y with
        | inl a' => exact False.elim hxy
        | inr b => exact hE a b hxy
      | inr b =>
        cases y with
        | inl a => exact (hE a b hxy).symm
        | inr b' => exact False.elim hxy

/-- Original historical question in two-sorted context notation. We
actually do not require the originally stated side-cardinality ≥3. -/
theorem context_conjecture [Fintype A] [Fintype B] (R : A → B → Prop)
    (hs : RelSubdirect R) (hu : RelUniform R) (hi : ¬RelDecomposable R)
    (hn : ∃ a b, ¬R a b) : (ofRelation R).Triangle := by
  obtain ⟨a,b,hab⟩ := hn
  exact (ofRelation R).source_conjecture (ofRelation_subdirect R hs)
    (ofRelation_uniform R hu) (fun hd => hi ((ofRelation_decomposable R).mp hd))
    ⟨Sum.inl a,Sum.inr b,rfl,hab⟩

#print axioms context_conjecture
end Czedli
