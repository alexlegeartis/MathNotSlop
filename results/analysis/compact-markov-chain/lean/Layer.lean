import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Positivity
open Set Filter Topology
namespace Layer
variable {A : Type}
noncomputable def pos (e : A ↪ ℕ) (x : A) : ℝ := 1/((e x:ℝ)+1)
lemma pos_ne (e : A ↪ ℕ) (x : A) : pos e x ≠ 0 := by unfold pos; positivity
lemma pos_inj (e : A ↪ ℕ) : Function.Injective (pos e) := by
  intro x y he
  unfold pos at he
  rw [one_div,one_div,inv_inj] at he
  exact e.injective (Nat.cast_injective (add_right_cancel he))
lemma pos_lim (e : A ↪ ℕ) : Tendsto (pos e) cofinite (𝓝 0) := by
  have he : Tendsto e cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact e.injective.tendsto_cofinite
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp he

abbrev W (e : A ↪ ℕ) := ↥(insert (0:ℝ) (range (pos e)))
noncomputable def tip (e : A ↪ ℕ) : W e := ⟨0,Or.inl rfl⟩
noncomputable def point (e : A ↪ ℕ) (a : A) : W e := ⟨pos e a,Or.inr ⟨a,rfl⟩⟩
theorem compact (e : A ↪ ℕ) : CompactSpace (W e) :=
  isCompact_iff_compactSpace.mp (pos_lim e).isCompact_insert_range_of_cofinite
lemma casesW (e : A ↪ ℕ) (x : W e) : x = tip e ∨ ∃ a, x = point e a := by
  rcases x.property with h|⟨a,h⟩
  · exact Or.inl (Subtype.ext h)
  exact Or.inr ⟨a,Subtype.ext h.symm⟩
lemma point_lim (e : A ↪ ℕ) : Tendsto (point e) cofinite (𝓝 (tip e)) :=
  tendsto_subtype_rng.mpr (pos_lim e)
lemma dense [Infinite A] (e : A ↪ ℕ) : DenseRange (point e) := by
  intro x
  rcases casesW e x with rfl|⟨a,rfl⟩
  · exact mem_closure_of_tendsto (point_lim e) (Eventually.of_forall fun i => mem_range_self i)
  exact subset_closure (mem_range_self a)
lemma isolated (e : A ↪ ℕ) (a : A) : IsOpen ({point e a} : Set (W e)) := by
  let v : {x : A // x ≠ a} → ℝ := fun x => pos e x.val
  have ht : Tendsto v cofinite (𝓝 0) :=
    (pos_lim e).comp Subtype.val_injective.tendsto_cofinite
  have hc := ht.isCompact_insert_range_of_cofinite.isClosed
  have eq : ({point e a} : Set (W e))ᶜ = Subtype.val ⁻¹' (insert 0 (range v)) := by
    ext x
    change x ≠ point e a ↔ x.val = 0 ∨ ∃ b, v b = x.val
    constructor
    · intro hn
      rcases x.property with h|⟨b,h⟩
      · exact Or.inl h
      exact Or.inr ⟨⟨b,fun he => hn (Subtype.ext (by subst b; exact h.symm))⟩,h⟩
    · rintro (h|⟨b,h⟩) rfl
      · exact pos_ne e a h
      exact b.property (pos_inj e h)
  rw [← isClosed_compl_iff,eq]
  exact hc.preimage continuous_subtype_val

theorem finite_cont {B : Type} [TopologicalSpace B] (e : A ↪ ℕ) (f : W e → B)
    (h : {a | f (point e a) ≠ f (tip e)}.Finite) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases casesW e x with rfl|⟨a,rfl⟩
  · have hc := (h.image (point e)).isClosed
    have hh : tip e ∈ (point e '' {a | f (point e a) ≠ f (tip e)})ᶜ := by
      rintro ⟨a,ha,he⟩
      exact ha (congrArg f he)
    apply (show ContinuousAt (fun _ : W e => f (tip e)) (tip e) from continuousAt_const).congr_of_eventuallyEq
    filter_upwards [hc.isOpen_compl.mem_nhds hh] with y hy
    rcases casesW e y with rfl|⟨a,rfl⟩
    · rfl
    by_contra hn
    exact hy ⟨a,hn,rfl⟩
  · apply (show ContinuousAt (fun _ : W e => f (point e a)) (point e a) from continuousAt_const).congr_of_eventuallyEq
    filter_upwards [(isolated e a).mem_nhds (mem_singleton (point e a))] with y hy
    rw [mem_singleton_iff.mp hy]
end Layer
