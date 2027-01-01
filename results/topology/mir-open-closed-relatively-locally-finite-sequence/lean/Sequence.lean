import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic

namespace Mir
open Set Filter Topology

/-- The limit and isolated terms of the standard convergent sequence. -/
inductive Seq where
  | lim : Seq
  | point : ℕ → Seq

def OpenSeq (U : Set Seq) : Prop :=
  Seq.lim∈U → ∃ N : ℕ, ∀ n≥N,Seq.point n∈U

instance seqTopology : TopologicalSpace Seq where
  IsOpen := OpenSeq
  isOpen_univ := fun _ ↦ ⟨0,fun _ _ ↦ trivial⟩
  isOpen_inter := by
    intro U V hU hV h
    obtain ⟨N,hN⟩ := hU h.1
    obtain ⟨M,hM⟩ := hV h.2
    exact ⟨max N M,fun n hn ↦ ⟨hN n ((le_max_left _ _).trans hn),hM n ((le_max_right _ _).trans hn)⟩⟩
  isOpen_sUnion := by
    intro C hC h
    obtain ⟨U,hU,hlim⟩ := h
    obtain ⟨N,hN⟩ := hC U hU hlim
    exact ⟨N,fun n hn ↦ ⟨U,hU,hN n hn⟩⟩

theorem seq_open_iff (U : Set Seq) : IsOpen U ↔ OpenSeq U := Iff.rfl
theorem seq_closed_lim {C : Set Seq} (h : Seq.lim∈C) : IsClosed C := by
  rw [←isOpen_compl_iff]
  change OpenSeq Cᶜ
  intro h'
  exact False.elim (h' h)

instance seqT1 : T1Space Seq := by
  constructor
  intro x
  cases x with
  | lim => exact seq_closed_lim (mem_singleton _)
  | point n =>
    rw [←isOpen_compl_iff]
    change OpenSeq ({Seq.point n}:Set Seq)ᶜ
    intro _
    refine ⟨n+1,?_⟩
    intro m hm he
    have e := Seq.point.inj (mem_singleton_iff.mp he)
    omega

def Tail (N : ℕ) : Set Seq := {x | match x with
  | Seq.lim => True
  | Seq.point n => N≤n}

theorem tail_lim (N : ℕ) : Seq.lim∈Tail N := trivial
theorem tail_closed (N : ℕ) : IsClosed (Tail N) := seq_closed_lim (tail_lim N)
theorem tail_infinite (N : ℕ) : (Tail N).Infinite := by
  have h : Function.Injective (fun n : ℕ ↦ Seq.point (N+n)) := by
    intro i j e
    have e' := Seq.point.inj e
    omega
  apply (Set.infinite_range_of_injective h).mono
  intro x hx
  obtain ⟨n,rfl⟩ := hx
  exact Nat.le_add_right _ _

instance seqCompact : CompactSpace Seq := by
  classical
  constructor
  apply isCompact_iff_finite_subcover.mpr
  intro ι U hU hcov
  have hlim : Seq.lim∈⋃ i,U i := hcov (mem_univ _)
  obtain ⟨i0,hi0⟩ := mem_iUnion.mp hlim
  have ho : OpenSeq (U i0) := hU i0
  obtain ⟨N,hN⟩ := ho hi0
  have hsmall (n : Fin N) : ∃ i,Seq.point n.val∈U i :=
    mem_iUnion.mp (hcov (mem_univ _))
  choose i hi using hsmall
  let T : Finset ι := insert i0 (Finset.univ.image i)
  refine ⟨T,?_⟩
  intro x _
  cases x with
  | lim => exact mem_iUnion.mpr ⟨i0,mem_iUnion.mpr ⟨by simp [T],hi0⟩⟩
  | point n =>
    by_cases hn : N≤n
    · exact mem_iUnion.mpr ⟨i0,mem_iUnion.mpr ⟨by simp [T],hN n hn⟩⟩
    · let k : Fin N := ⟨n,by omega⟩
      exact mem_iUnion.mpr ⟨i k,mem_iUnion.mpr
        ⟨by simp [T],hi k⟩⟩
end Mir
