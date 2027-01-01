import LocalFinite
import Sequence

namespace Mir
open Set Filter Topology

def seqMap : X→Seq
  | Sum.inl d => Seq.point (level d)
  | Sum.inr _ => Seq.lim

theorem seqMap_surj : Function.Surjective seqMap := by
  intro y
  cases y with
  | lim => exact ⟨Sum.inr (selected (branchSel (fun _ ↦ false))),rfl⟩
  | point n => exact ⟨Sum.inl (mkD n (fun _ ↦ false) 0),rfl⟩

theorem seqMap_continuous : Continuous seqMap := by
  rw [continuous_def]
  intro U hU
  change OpenCond (seqMap ⁻¹' U)
  intro p hp
  have hlim : Seq.lim∈U := hp
  have hU' : OpenSeq U := hU
  obtain ⟨N,hN⟩ := hU' hlim
  let S : Set D := {d | level d<N}
  have hS : S.Finite := (finite_low N).subset (fun d hd ↦ show level d≤N from le_of_lt hd)
  let A := core p \ S
  have hA : CoreValid p A := ⟨inter_mem (core_mem p) (finite_avoid p hS),diff_subset⟩
  refine ⟨A,N,[],hA,good_nil,?_⟩
  intro x hx
  cases x with
  | inl d =>
    change Seq.point (level d)∈U
    rcases inl_basic.mp hx with ha|hf
    · exact hN _ (le_of_not_gt ha.2)
    · exact hN _ (filler_level hf)
  | inr q => exact hlim

theorem seqMap_open : IsOpenMap seqMap := by
  intro V hV
  change OpenSeq (seqMap '' V)
  intro hlim
  obtain ⟨x,hx,hfx⟩ := hlim
  cases x with
  | inl d => cases hfx
  | inr p =>
    obtain ⟨A,N,L,hA,hL,hsub⟩ := open_basis hV p hx
    refine ⟨max N L.length,?_⟩
    intro n hn
    obtain ⟨d,hd,hlev⟩ := filler_tail (code p) N L hL n hn
    exact ⟨Sum.inl d,hsub (inl_basic.mpr (Or.inr hd)),by simp [seqMap,hlev]⟩

theorem seqMap_closed : IsClosedMap seqMap := by
  intro C hC
  by_cases h : ∃ p : P, (Sum.inr p : X)∈C
  · obtain ⟨p,hp⟩ := h
    exact seq_closed_lim ⟨Sum.inr p,hp,rfl⟩
  · exact ((closed_discrete_finite C hC (fun p hp ↦ h ⟨p,hp⟩)).image seqMap).isClosed

theorem seqMap_finite_fiber (n : ℕ) : (seqMap ⁻¹' {Seq.point n}).Finite := by
  apply ((finite_level n).image (Sum.inl : D→X)).subset
  intro x hx
  cases x with
  | inl d =>
    have e : Seq.point (level d)=Seq.point n := mem_singleton_iff.mp hx
    exact ⟨d,Seq.point.inj e,rfl⟩
  | inr p => have e : Seq.lim=Seq.point n := mem_singleton_iff.mp hx; cases e

theorem seqMap_isolated_fiber (n : ℕ) (x : X) (hx : seqMap x=Seq.point n) :
    IsOpen ({x}:Set X) := by
  cases x with
  | inl d => exact isolated d
  | inr p => cases hx

theorem seq_not_RLF : ¬RelLocFinite Seq := by
  intro h
  obtain ⟨U,hU,hFL⟩ := h Seq.lim
  obtain ⟨V,hVU,hV,hlim⟩ := mem_nhds_iff.mp hU
  have hV' : OpenSeq V := hV
  obtain ⟨N,hN⟩ := hV' hlim
  have hsub : Tail N⊆U := by
    intro x hx
    cases x with
    | lim => exact hVU hlim
    | point n => exact hVU (hN n hx)
  exact tail_infinite N (hFL _ hsub (tail_closed N))

end Mir
