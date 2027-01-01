import Domain
import Mathlib.Topology.Separation.Hausdorff

namespace Mir
open Set Filter

theorem avoid_isolated (p : P) (d : D) :
    ∃ U : Set X, IsOpen U ∧ (Sum.inr p : X)∈U ∧ (Sum.inl d : X)∉U := by
  let A := core p \ {d}
  have hA : CoreValid p A := ⟨inter_mem (core_mem p) (finite_avoid p (finite_singleton d)),diff_subset⟩
  let L : List (Set D) := [{d}]
  have hL : GoodList L := good_singleton _ (sparse_singleton d)
  refine ⟨Basic p A 0 L,basic_open p A 0 L hA hL,inr_basic.mpr rfl,?_⟩
  intro h
  rcases inl_basic.mp h with h|h
  · exact h.2 (mem_singleton d)
  · exact h.2 {d} (by simp [L]) (mem_singleton d)

theorem separate_P (p q : P) (hpq : p≠q) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ (Sum.inr p : X)∈U ∧
      (Sum.inr q : X)∈V ∧ Disjoint U V := by
  obtain ⟨B,hBp,hBq⟩ := separate_filters p q hpq
  let A := core p∩B
  let C := core q∩Bᶜ
  have hA : CoreValid p A := ⟨inter_mem (core_mem p) hBp,inter_subset_left⟩
  have hC : CoreValid q C := ⟨inter_mem (core_mem q) hBq,inter_subset_left⟩
  have ha : Sparse A := sparse_subset (core_sparse p) hA.2
  have hc : Sparse C := sparse_subset (core_sparse q) hC.2
  obtain ⟨N,hN⟩ := filler_disjoint_tail (fun h ↦ hpq (code_inj h))
  refine ⟨Basic p A N [C],Basic q C N [A],basic_open p A N [C] hA (good_singleton C hc),
    basic_open q C N [A] hC (good_singleton A ha),inr_basic.mpr rfl,inr_basic.mpr rfl,?_⟩
  rw [Set.disjoint_left]
  intro x hx hy
  cases x with
  | inl d =>
    rcases inl_basic.mp hx with hx|hx <;> rcases inl_basic.mp hy with hy|hy
    · exact hy.2 hx.2
    · exact hy.2 A (by simp) hx
    · exact hx.2 C (by simp) hy
    · exact Set.disjoint_left.mp (hN [C] [A]) hx hy
  | inr r =>
    exact hpq ((inr_basic.mp hx).symm.trans (inr_basic.mp hy))

instance domainT2 : T2Space X := by
  constructor
  intro x y hxy
  cases x with
  | inl d =>
    cases y with
    | inl e =>
      refine ⟨{Sum.inl d},{Sum.inl e},isolated d,isolated e,mem_singleton _,mem_singleton _,?_⟩
      rw [Set.disjoint_left]
      intro z hz hze
      exact hxy ((mem_singleton_iff.mp hz).symm.trans (mem_singleton_iff.mp hze))
    | inr q =>
      obtain ⟨V,hV,hq,hd⟩ := avoid_isolated q d
      refine ⟨{Sum.inl d},V,isolated d,hV,mem_singleton _,hq,?_⟩
      rw [Set.disjoint_left]
      intro z hz hzV
      exact hd ((mem_singleton_iff.mp hz) ▸ hzV)
  | inr p =>
    cases y with
    | inl e =>
      obtain ⟨U,hU,hp,he⟩ := avoid_isolated p e
      refine ⟨U,{Sum.inl e},hU,isolated e,hp,mem_singleton _,?_⟩
      rw [Set.disjoint_left]
      intro z hzU hz
      exact he ((mem_singleton_iff.mp hz) ▸ hzU)
    | inr q =>
      exact separate_P p q (fun h ↦ hxy (congrArg Sum.inr h))
end Mir
