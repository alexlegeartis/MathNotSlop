import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.DiscreteSubset
import Mathlib.Tactic.NormNum
open Cardinal Set TopologicalSpace
namespace Mykh
abbrev Index : Type := (ℵ₁ : Cardinal.{0}).ord.ToType
theorem unc_index : Uncountable Index := by
  rw [← aleph0_lt_mk_iff]
  simpa [Index] using (aleph0_lt_aleph_one : (ℵ₀ : Cardinal.{0}) < ℵ₁)
theorem count_index (i : Index) : Countable (Iic i) := by
  have h : (Iio i).Countable :=
    le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (mk_Iio_toType_ord_lt i))
  have eq : Iic i = insert i (Iio i) := by ext x; simp [le_iff_eq_or_lt]
  rw [eq]
  exact (h.insert i).to_subtype
theorem index_embed : ∃ t : Index → ℝ, Function.Injective t ∧ ∀ i, t i ∈ Ioo (0:ℝ) 1 := by
  have h : #Index ≤ #(Ioo (0:ℝ) 1) := by
    rw [mk_Ioo_real zero_lt_one]
    simpa [Index] using aleph_one_le_continuum
  obtain ⟨e⟩ := h
  exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,fun i => (e i).property⟩
theorem cube_not_second {ι Y : Type*} [Uncountable ι] [TopologicalSpace Y] [T2Space Y]
    (a b : Y) (hne : a ≠ b) : ¬ SecondCountableTopology (ι → Y) := by
  classical
  intro hs
  let f : ι → ι → Y := fun i j => if i=j then a else b
  have e (i j : ι) : f i j ≠ b ↔ i=j := by simp [f,hne]
  have hd : IsDiscrete (range f) := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    rintro _ ⟨i,rfl⟩
    refine ⟨{v | v i ≠ b},isOpen_ne_fun (continuous_apply i) continuous_const,?_⟩
    ext x
    constructor
    · rintro ⟨h,⟨j,rfl⟩⟩
      rw [(e j i).mp h]; rfl
    · intro hx; rw [mem_singleton_iff] at hx; subst x
      exact ⟨(e i i).mpr rfl,mem_range_self _⟩
  letI : DiscreteTopology (range f) := isDiscrete_iff_discreteTopology.mp hd
  letI : Countable (range f) := separableSpace_iff_countable.mp inferInstance
  have hi : Function.Injective (rangeFactorization f) := by
    intro i j h
    have ee : f i = f j := congrArg Subtype.val h
    exact (e i j).mp (by rw [ee]; exact (e j j).mpr rfl)
  exact not_countable (Function.Injective.countable hi)
end Mykh
