import Blocks
import Mathlib.Topology.Basic

namespace Mir
open Set Filter

def CoreValid (p : P) (A : Set D) : Prop := A∈p.val ∧ A⊆core p
theorem core_valid (p : P) : CoreValid p (core p) := ⟨core_mem p,Subset.rfl⟩
theorem core_inter {p : P} {A B : Set D} (hA : CoreValid p A) (hB : CoreValid p B) :
    CoreValid p (A∩B) := ⟨inter_mem hA.1 hB.1,fun _ hd ↦ hA.2 hd.1⟩

noncomputable def Basic (p : P) (A : Set D) (N : ℕ) (L : List (Set D)) : Set X :=
  {x | match x with
    | Sum.inl d => d∈A ∨ d∈Fill (code p) N L
    | Sum.inr q => q=p}

@[simp] theorem inl_basic {p : P} {A : Set D} {N : ℕ} {L : List (Set D)} {d : D} :
    (Sum.inl d : X) ∈ Basic p A N L ↔ d∈A ∨ d∈Fill (code p) N L := Iff.rfl
@[simp] theorem inr_basic {p q : P} {A : Set D} {N : ℕ} {L : List (Set D)} :
    (Sum.inr q : X) ∈ Basic p A N L ↔ q=p := Iff.rfl

theorem basic_merge (p : P) (A B : Set D) (N M : ℕ) (L K : List (Set D)) :
    Basic p (A∩B) (max N M) (L++K)⊆ Basic p A N L ∩ Basic p B M K := by
  intro x hx
  cases x with
  | inl d =>
    simp only [inl_basic,mem_inter_iff] at hx ⊢
    rcases hx with h|h
    · exact ⟨Or.inl h.1,Or.inl h.2⟩
    · have h' := filler_merge (code p) N M L K h
      exact ⟨Or.inr h'.1,Or.inr h'.2⟩
  | inr q => simp only [inr_basic,mem_inter_iff] at hx ⊢; exact ⟨hx,hx⟩

def OpenCond (U : Set X) : Prop :=
  ∀ p : P, (Sum.inr p : X)∈U →
    ∃ (A : Set D) (N : ℕ) (L : List (Set D)),
      CoreValid p A ∧ GoodList L ∧ Basic p A N L ⊆ U

noncomputable instance domainTopology : TopologicalSpace X where
  IsOpen := OpenCond
  isOpen_univ := fun p _ ↦ ⟨core p,0,[],core_valid p,good_nil,subset_univ _⟩
  isOpen_inter := by
    intro U V hU hV p hp
    obtain ⟨A,N,L,hA,hL,hsub⟩ := hU p hp.1
    obtain ⟨B,M,K,hB,hK,hsub'⟩ := hV p hp.2
    exact ⟨A∩B,max N M,L++K,core_inter hA hB,good_append hL hK,
      (basic_merge p A B N M L K).trans (inter_subset_inter hsub hsub')⟩
  isOpen_sUnion := by
    intro C hC p hp
    obtain ⟨U,hU,hpU⟩ := hp
    obtain ⟨A,N,L,hA,hL,hsub⟩ := hC U hU p hpU
    exact ⟨A,N,L,hA,hL,hsub.trans (subset_sUnion_of_mem hU)⟩

theorem basic_open (p : P) (A : Set D) (N : ℕ) (L : List (Set D))
    (hA : CoreValid p A) (hL : GoodList L) : IsOpen (Basic p A N L) := by
  change OpenCond _
  intro q hq
  have he := inr_basic.mp hq
  subst q
  exact ⟨A,N,L,hA,hL,Subset.rfl⟩

theorem isolated (d : D) : IsOpen ({Sum.inl d}:Set X) := by
  change OpenCond _
  intro p h
  simp at h

theorem open_basis {U : Set X} (hU : IsOpen U) (p : P) (hp : (Sum.inr p : X)∈U) :
    ∃ (A : Set D) (N : ℕ) (L : List (Set D)),
      CoreValid p A ∧ GoodList L ∧ Basic p A N L ⊆ U := hU p hp

theorem core_nonempty {p : P} {A : Set D} (hA : CoreValid p A) : A.Nonempty :=
  Ultrafilter.nonempty_of_mem hA.1
end Mir
