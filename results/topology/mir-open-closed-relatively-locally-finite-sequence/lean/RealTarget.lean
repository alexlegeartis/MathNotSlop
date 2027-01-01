import Mapping
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Mir
open Set Filter Topology

noncomputable def value : Seq→ℝ
  | Seq.lim => 0
  | Seq.point n => 1/((n:ℝ)+1)

theorem value_pos (n : ℕ) : 0<value (Seq.point n) := by
  change 0<(1:ℝ)/((n:ℝ)+1)
  positivity

theorem value_inj : Function.Injective value := by
  intro x y h
  cases x with
  | lim =>
    cases y with
    | lim => rfl
    | point n =>
      have hp := value_pos n
      change 0=value (Seq.point n) at h
      linarith
  | point n =>
    cases y with
    | lim =>
      have hp := value_pos n
      change value (Seq.point n)=0 at h
      linarith
    | point m =>
      have he : (n:ℝ)+1=(m:ℝ)+1 := by
        apply inv_injective
        simpa [value,one_div] using h
      have hnm : n=m := by exact_mod_cast (add_right_cancel he)
      exact congrArg Seq.point hnm

def Y : Set ℝ := range value
abbrev RealSeq := {y : ℝ // y∈Y}

theorem Y_exact (x : ℝ) : x∈Y ↔ x=0 ∨ ∃ n : ℕ, 0<n ∧ x=1/(n:ℝ) := by
  constructor
  · intro hx
    obtain ⟨s,rfl⟩ := hx
    cases s with
    | lim => exact Or.inl rfl
    | point n => exact Or.inr ⟨n+1,by omega,by simp [value,Nat.cast_succ]⟩
  · intro h
    rcases h with rfl|⟨n,hn,rfl⟩
    · exact ⟨Seq.lim,rfl⟩
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      exact ⟨Seq.point k,by simp [value,Nat.cast_succ]⟩

noncomputable def toY (x : Seq) : RealSeq := ⟨value x,⟨x,rfl⟩⟩
theorem toY_inj : Function.Injective toY := fun _ _ h ↦ value_inj (congrArg Subtype.val h)
theorem toY_surj : Function.Surjective toY := by
  intro y
  obtain ⟨x,hx⟩ := y.property
  exact ⟨x,Subtype.ext hx⟩

theorem value_continuous : Continuous value := by
  rw [continuous_def]
  intro U hU
  change OpenSeq (value ⁻¹' U)
  intro hlim
  have h0 : (0:ℝ)∈U := hlim
  exact eventually_atTop.mp ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually (hU.mem_nhds h0))

theorem toY_continuous : Continuous toY :=
  value_continuous.subtype_mk (fun x ↦ ⟨x,rfl⟩)

theorem toY_homeomorph : IsHomeomorph toY :=
  isHomeomorph_iff_continuous_bijective.mpr ⟨toY_continuous,toY_inj,toY_surj⟩

noncomputable def realMap : X→RealSeq := toY ∘ seqMap
theorem realMap_continuous : Continuous realMap := toY_continuous.comp seqMap_continuous
theorem realMap_surj : Function.Surjective realMap := toY_surj.comp seqMap_surj
theorem realMap_open : IsOpenMap realMap := toY_homeomorph.isOpenMap.comp seqMap_open
theorem realMap_closed : IsClosedMap realMap := toY_homeomorph.isClosedMap.comp seqMap_closed

theorem real_fiber_eq (s : Seq) :
    realMap ⁻¹' {toY s} = seqMap ⁻¹' {s} := by
  ext x
  simp only [mem_preimage,mem_singleton_iff,realMap,Function.comp_apply]
  exact ⟨fun h ↦ toY_inj h,congrArg toY⟩

theorem realMap_finite_nonzero_fiber (y : RealSeq) (hy : y.val≠0) :
    (realMap ⁻¹' {y}).Finite := by
  obtain ⟨s,rfl⟩ := toY_surj y
  cases s with
  | lim => exact False.elim (hy rfl)
  | point n => rw [real_fiber_eq]; exact seqMap_finite_fiber n

theorem realMap_isolated_nonzero_fiber (y : RealSeq) (hy : y.val≠0)
    (x : X) (hx : realMap x=y) : IsOpen ({x}:Set X) := by
  obtain ⟨s,rfl⟩ := toY_surj y
  cases s with
  | lim => exact False.elim (hy rfl)
  | point n => exact seqMap_isolated_fiber n x (toY_inj hx)

theorem RLF_pullback {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {g : A→B} (hg : IsHomeomorph g) (h : RelLocFinite B) : RelLocFinite A := by
  intro a
  obtain ⟨V,hV,hFL⟩ := h (g a)
  refine ⟨g⁻¹' V,hg.continuous.continuousAt.preimage_mem_nhds hV,?_⟩
  intro C hC hClosed
  have hfin : (g '' C).Finite := hFL _ (image_subset_iff.mpr hC) (hg.isClosedMap _ hClosed)
  exact (finite_image_iff hg.injective.injOn).mp hfin

theorem realSeq_not_RLF : ¬RelLocFinite RealSeq :=
  fun h ↦ seq_not_RLF (RLF_pullback toY_homeomorph h)
end Mir
