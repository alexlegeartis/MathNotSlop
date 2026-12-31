/-
Ported local lemmas from Mathlib:
  Mathlib/Topology/Instances/AddCircle/DenseSubgroup.lean
  Mathlib/Topology/Algebra/Group/SubmonoidClosure.lean
Copyright (c) 2024 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in Mathlib's LICENSE file.
The source modules were not in the pinned compiled cache; no cache changes.
-/
import Plateau
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Topology.Algebra.Group.Basic

namespace MS
open Set Filter Function
open scoped Pointwise Topology

theorem dense_pair_iff {a b : ℝ} :
    Dense (AddSubgroup.closure {a, b} : Set ℝ) ↔ Irrational (a / b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [pair_comm]
    simpa [← AddSubgroup.zmultiples_eq_closure] using! not_denseRange_zsmul
  constructor
  · rintro hd ⟨r, hr⟩
    refine not_denseRange_zsmul (a := b / r.den) <| hd.mono ?_
    rw [← AddSubgroup.coe_zmultiples, SetLike.coe_subset_coe, AddSubgroup.closure_le,
      AddSubgroup.coe_zmultiples, pair_subset_iff]
    refine ⟨⟨r.num, ?_⟩, r.den, ?_⟩
    · simp [field, mul_div_left_comm _ b, ← Rat.cast_def, hr]
    · simp [field]
  · intro h
    contrapose h
    rcases (AddSubgroup.dense_or_cyclic _).resolve_left h with ⟨c, hc⟩
    have : {a, b} ⊆ range (· • c : ℤ → ℝ) := by
      rw [← AddSubgroup.coe_zmultiples, AddSubgroup.zmultiples_eq_closure, ← hc]
      apply AddSubgroup.subset_closure
    rcases pair_subset_iff.1 this with ⟨⟨m, rfl⟩, n, rfl⟩
    simp_all [mul_div_mul_right]

theorem dense_circle_zsmul {a p : ℝ} :
    DenseRange (· • a : ℤ → AddCircle p) ↔ Irrational (a / p) := by
  rw [← dense_pair_iff, DenseRange,
    ← QuotientAddGroup.dense_preimage_mk, ← QuotientAddGroup.coe_mk',
    ← AddSubgroup.coe_zmultiples, ← AddSubgroup.coe_comap, ← AddMonoidHom.map_zmultiples,
    AddSubgroup.comap_map_eq, QuotientAddGroup.ker_mk', AddSubgroup.zmultiples_eq_closure,
    AddSubgroup.zmultiples_eq_closure, ← AddSubgroup.closure_union, insert_eq]

section Compact
variable {G : Type*}

@[to_additive]
theorem local_mapClusterPt_atTop_zpow_iff_pow [DivInvMonoid G] [TopologicalSpace G] {x y : G} :
    MapClusterPt x atTop (y ^ · : ℤ → G) ↔ MapClusterPt x atTop (y ^ · : ℕ → G) := by
  simp_rw [MapClusterPt, ← Nat.map_cast_int_atTop, map_map, comp_def, zpow_natCast]

variable [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]

@[to_additive]
theorem local_mapClusterPt_self_zpow_atTop_pow (x : G) (m : ℤ) :
    MapClusterPt (x ^ m) atTop (x ^ · : ℕ → G) := by
  obtain ⟨y, hy⟩ : ∃ y, MapClusterPt y atTop (x ^ · : ℤ → G) :=
    exists_clusterPt_of_compactSpace _
  rw [← local_mapClusterPt_atTop_zpow_iff_pow]
  have H : MapClusterPt (x ^ m) (atTop.curry atTop) ↿(fun a b ↦ x ^ (m + b - a)) := by
    have : ContinuousAt (fun yz ↦ x ^ m * yz.2 / yz.1) (y, y) := by fun_prop
    simpa only [comp_def, ← zpow_sub, ← zpow_add, div_eq_mul_inv, Prod.map, mul_inv_cancel_right]
      using! (hy.curry_prodMap hy).continuousAt_comp this
  suffices Tendsto ↿(fun a b ↦ m + b - a) (atTop.curry atTop) atTop from H.of_comp this
  refine Tendsto.curry <| .of_forall fun a ↦ ?_
  simp only [sub_eq_add_neg]
  exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left atTop m tendsto_id)

end Compact

theorem dense_nonnegative_circle {a p : ℝ} [Fact (0<p)] (h : Irrational (a/p)) :
    DenseRange (fun n : ℕ => n • (a : AddCircle p)) := by
  have hz : DenseRange (fun n : ℤ => n • (a : AddCircle p)) :=
    dense_circle_zsmul.mpr h
  intro y
  apply closure_minimal _ isClosed_closure (hz y)
  rintro z ⟨m,rfl⟩
  have hm := local_mapClusterPt_self_zsmul_atTop_nsmul (a : AddCircle p) m
  rw [mem_closure_iff_clusterPt]
  exact ClusterPt.mono hm (le_principal_iff.2 range_mem_map)

end MS
