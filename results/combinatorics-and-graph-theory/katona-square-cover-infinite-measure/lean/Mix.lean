import Shrink
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open Set MeasureTheory
open scoped ENNReal
namespace Katona
noncomputable section
open Classical
variable (K : ℕ → Set Bits)
def lift (j : ℕ) (x : Bits) : ↥(space K) :=
  ⟨(K j).piecewise (emb j) (fun _ => 0) x, by
    by_cases h : x ∈ K j
    · simp only [Set.piecewise, if_pos h]
      exact Or.inr (mem_iUnion.mpr ⟨j,x,h,rfl⟩)
    · simp [Set.piecewise,h,space]⟩
lemma lift_val {j : ℕ} {x : Bits} (hx : x ∈ K j) :
    (lift K j x).val = emb j x := by simp [lift,Set.piecewise,hx]
lemma lift_ct (j : ℕ) : ContinuousOn (lift K j) (K j) :=
  Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    ((emb_ct j).continuousOn.congr fun _ hx => lift_val K hx)
lemma lift_meas (j : ℕ) (h : MeasurableSet (K j)) : Measurable (lift K j) :=
  Measurable.subtype_mk ((emb_ct j).measurable.piecewise h measurable_const)
variable (m : Measure Bits) (p : ℕ → ℝ≥0∞)
def mix : Measure ↥(space K) :=
  Measure.sum fun j => (p j / m (K j)) • (m.restrict (K j)).map (lift K j)
lemma mix_eval (hk : ∀ j, MeasurableSet (K j)) {A : Set ↥(space K)} (ha : MeasurableSet A) :
    mix K m p A = ∑' j, p j / m (K j) * m (K j ∩ lift K j ⁻¹' A) := by
  rw [mix,Measure.sum_apply _ ha]
  apply tsum_congr
  intro j
  rw [Measure.smul_apply,Measure.map_apply (lift_meas K j (hk j)) ha,
    Measure.restrict_apply ((lift_meas K j (hk j)) ha),inter_comm]
  rfl
lemma mix_prob [IsFiniteMeasure m] (hk : ∀ j, MeasurableSet (K j))
    (hq : ∀ j, m (K j) ≠ 0) (hp : ∑' j, p j = 1) : IsProbabilityMeasure (mix K m p) := by
  constructor
  rw [mix_eval K m p hk MeasurableSet.univ,← hp]
  apply tsum_congr
  intro j
  simp only [preimage_univ,inter_univ]
  exact ENNReal.div_mul_cancel (hq j) (measure_ne_top _ _)
lemma mix_le (hk : ∀ j, MeasurableSet (K j)) {A : Set ↥(space K)} (ha : MeasurableSet A)
    (j : ℕ) : p j / m (K j) * m (K j ∩ lift K j ⁻¹' A) ≤ mix K m p A := by
  rw [mix_eval K m p hk ha]
  exact ENNReal.le_tsum j
lemma mix_null [NullSingletonClass m] (hk : ∀ j, MeasurableSet (K j)) (z : ↥(space K)) :
    mix K m p {z} = 0 := by
  rw [mix_eval K m p hk (measurableSet_singleton z)]
  apply ENNReal.tsum_eq_zero.mpr
  intro j
  have hs : (K j ∩ lift K j ⁻¹' {z}).Subsingleton := by
    intro x hx y hy
    apply emb_inj j
    rw [← lift_val K hx.1,← lift_val K hy.1]
    exact congrArg Subtype.val ((show lift K j x = z from hx.2).trans
      (show lift K j y = z from hy.2).symm)
  rw [hs.measure_zero m,mul_zero]
lemma mix_image (hk : ∀ j, MeasurableSet (K j)) (i : ℕ) {C : Set Bits}
    (hc : C ⊆ K i) (h : IsCompact C) :
    mix K m p (lift K i '' C) = p i / m (K i) * m C := by
  rw [mix_eval K m p hk (h.image_of_continuousOn ((lift_ct K i).mono hc)).measurableSet]
  rw [tsum_eq_single i]
  · have e : K i ∩ lift K i ⁻¹' (lift K i '' C) = C := by
      ext x
      constructor
      · rintro ⟨hx,y,hy,he⟩
        have H := congrArg Subtype.val he
        rw [lift_val K (hc hy),lift_val K hx] at H
        exact emb_inj i H ▸ hy
      · exact fun hx => ⟨hc hx,x,hx,rfl⟩
    rw [e]
  · intro j hji
    have e : K j ∩ lift K j ⁻¹' (lift K i '' C) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨hx,y,hy,he⟩
      have H := congrArg Subtype.val he
      rw [lift_val K (hc hy),lift_val K hx] at H
      exact hji (tag_eq H.symm)
    rw [e,measure_empty,mul_zero]
end
end Katona
