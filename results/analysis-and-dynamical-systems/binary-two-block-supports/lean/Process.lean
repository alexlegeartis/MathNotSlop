import RamseyChecked
import MixedDimension
import Mathlib.MeasureTheory.Measure.Real
open Set Function MeasureTheory
open scoped ENNReal BigOperators
namespace BinaryTwoBlock

abbrev Seq (α : Type*) := ℤ→α

def seqShift {α : Type*} (k : ℤ) (x : Seq α) : Seq α := fun j=>x (j+k)
def Stationary {α : Type*} [MeasurableSpace α] (μ : Measure (Seq α)) : Prop :=
  ∀ k : ℤ,MeasurePreserving (seqShift k) μ μ

def Determined {α : Type*} (D : Set ℤ) (A : Set (Seq α)) : Prop :=
  ∀ x y, (∀ j∈D,x j=y j)→(x∈A ↔ y∈A)
def OneDependent {α : Type*} [MeasurableSpace α] (μ : Measure (Seq α)) : Prop :=
  ∀ (i : ℤ) (A B : Set (Seq α)),MeasurableSet A→MeasurableSet B→
    Determined (Iic i) A→Determined (Ici (i+2)) B→μ (A∩B)=μ A*μ B

def cylinder : Word→ℤ→Set (Seq Bool)
| [],_=>univ
| b::w,k=>{x | x k=b} ∩ cylinder w (k+1)

theorem cylinder_measurable (w : Word) (k : ℤ) : MeasurableSet (cylinder w k) := by
  induction w generalizing k with
  | nil=>exact MeasurableSet.univ
  | cons b w ih=>exact (measurable_pi_apply k (measurableSet_singleton b)).inter (ih _)

theorem cylinder_append (u v : Word) (k : ℤ) :
    cylinder (u++v) k = cylinder u k ∩ cylinder v (k+u.length) := by
  induction u generalizing k with
  | nil=>simp [cylinder]
  | cons b u ih=>
    change {x | x k=b} ∩ cylinder (u++v) (k+1) =
      ({x | x k=b} ∩ cylinder u (k+1)) ∩ cylinder v (k+(u.length+1 : ℕ))
    rw [ih,Set.inter_assoc]
    have he : k+1+(u.length:ℤ)=k+(u.length+1:ℕ) := by push_cast; ring
    rw [he]

theorem cylinder_shift (w : Word) (k t : ℤ) :
    seqShift t ⁻¹' cylinder w k=cylinder w (k+t) := by
  induction w generalizing k with
  | nil=>rfl
  | cons b w ih=>
    change seqShift t ⁻¹' ({x | x k=b} ∩ cylinder w (k+1)) =
      {x | x (k+t)=b} ∩ cylinder w (k+t+1)
    rw [preimage_inter,ih]
    simp [seqShift,show k+1+t=k+t+1 by ring]

theorem cylinder_measure_shift {μ : Measure (Seq Bool)} (hs : Stationary μ) (w : Word) (k : ℤ) :
    μ (cylinder w k)=μ (cylinder w 0) := by
  have he := (hs k).measure_preimage (cylinder_measurable w 0).nullMeasurableSet
  rw [cylinder_shift,zero_add] at he
  exact he

theorem cylinder_determined (w : Word) (k : ℤ) (D : Set ℤ)
    (hD : ∀ j : ℤ,k≤j→j<k+(w.length:ℤ)→j∈D) :
    Determined D (cylinder w k) := by
  induction w generalizing k with
  | nil=>intro x y h; simp [cylinder]
  | cons b w ih=>
    intro x y he
    have hk : k∈D := hD k le_rfl (by simp)
    have htail := ih (k+1) (fun j hj hj'=>hD j (by omega) (by simp; omega))
    change (x k=b ∧ x∈cylinder w (k+1)) ↔ (y k=b ∧ y∈cylinder w (k+1))
    rw [he k hk,htail x y he]

theorem cylinder_left_union (w : Word) (k : ℤ) :
    cylinder (false::w) k ∪ cylinder (true::w) k = cylinder w (k+1) := by
  ext x
  cases h : x k <;> simp [cylinder,h]

theorem cylinder_left_disj (w : Word) (k : ℤ) :
    Disjoint (cylinder (false::w) k) (cylinder (true::w) k) := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact Bool.noConfusion (hx.1.symm.trans hy.1)

theorem cylinder_gap_union (u v : Word) (k : ℤ) :
    cylinder (u++[false]++v) k ∪ cylinder (u++[true]++v) k =
      cylinder u k ∩ cylinder v (k+u.length+1) := by
  rw [List.append_assoc,List.append_assoc,cylinder_append u ([false]++v),cylinder_append u ([true]++v)]
  ext x
  cases h : x (k+u.length) <;> simp [cylinder,h]

theorem cylinder_gap_disj (u v : Word) (k : ℤ) :
    Disjoint (cylinder (u++[false]++v) k) (cylinder (u++[true]++v) k) := by
  rw [List.append_assoc,List.append_assoc,cylinder_append u ([false]++v),cylinder_append u ([true]++v),Set.disjoint_left]
  intro x hx hy
  exact Bool.noConfusion (hx.2.1.symm.trans hy.2.1)

noncomputable def processLaw (μ : Measure (Seq Bool)) [IsProbabilityMeasure μ]
    (hs : Stationary μ) (hd : OneDependent μ) : Law where
  p w := μ.real (cylinder w 0)
  nonneg := fun w=>ENNReal.toReal_nonneg
  empty := by simp [cylinder,Measure.real]
  left := fun w=>by
    rw [←measureReal_union (cylinder_left_disj w 0) (cylinder_measurable _ _),cylinder_left_union]
    exact congrArg ENNReal.toReal (cylinder_measure_shift hs w 1)
  right := fun w=>by
    have he : cylinder (w++[false]) 0 ∪ cylinder (w++[true]) 0 = cylinder w 0 := by
      simpa [List.append_assoc,cylinder] using cylinder_gap_union w [] 0
    have hdis : Disjoint (cylinder (w++[false]) 0) (cylinder (w++[true]) 0) := by
      simpa using cylinder_gap_disj w [] 0
    rw [←measureReal_union hdis (cylinder_measurable _ _),he]
  gap := fun u v=>by
    rw [←measureReal_union (cylinder_gap_disj u v 0) (cylinder_measurable _ _),cylinder_gap_union]
    have hpu : Determined (Iic ((u.length:ℤ)-1)) (cylinder u 0) :=
      cylinder_determined u 0 _ (by intro j hj hj'; simp; omega)
    have hpv : Determined (Ici ((u.length:ℤ)-1+2)) (cylinder v (0+u.length+1)) :=
      cylinder_determined v _ _ (by intro j hj hj'; simp; omega)
    have he := hd ((u.length:ℤ)-1) _ _ (cylinder_measurable _ _) (cylinder_measurable _ _) hpu hpv
    change (μ (cylinder u 0 ∩ cylinder v (0+u.length+1))).toReal =
      (μ (cylinder u 0)).toReal*(μ (cylinder v 0)).toReal
    rw [he,ENNReal.toReal_mul,cylinder_measure_shift hs v]

theorem process_occurs {μ : Measure (Seq Bool)} [IsProbabilityMeasure μ] (hs : Stationary μ)
    (hd : OneDependent μ) (w : Word) :
    occurs (processLaw μ hs hd) w ↔ 0<μ (cylinder w 0) := by
  change 0<(μ (cylinder w 0)).toReal ↔ _
  rw [ENNReal.toReal_pos_iff]
  exact ⟨fun h=>h.1,fun h=>⟨h,measure_lt_top _ _⟩⟩

theorem run_dim_both (P : Law) {a : ℕ} (ha : 0<a) :
    (ShortestMissing (occurs P) (run a) → MinDim P a) ∧
    (ShortestMissing (occurs P) (swap (run a)) → MinDim P a) := by
  exact ⟨run_dimension P ha,fun h=>minDim_swap P a (run_dimension (swapLaw P) ha (shortest_swap P h))⟩

theorem mixed_dim_both (P : Law) {a : ℕ} (ha : 0<a) :
    (ShortestMissing (occurs P) (mixed a) → MinDim P (a+1)) ∧
    (ShortestMissing (occurs P) (swap (mixed a)) → MinDim P (a+1)) := by
  exact ⟨mixed_dimension P ha,fun h=>minDim_swap P _ (mixed_dimension (swapLaw P) ha (shortest_swap P h))⟩

theorem alt_dim_both (P : Law) (a : ℕ) :
    (ShortestMissing (occurs P) (alt a) → MinDim P (a+1)) ∧
    (ShortestMissing (occurs P) (swap (alt a)) → MinDim P (a+1)) := by
  exact ⟨alternating_dimension P,fun h=>minDim_swap P _ (alternating_dimension (swapLaw P) (shortest_swap P h))⟩

def ProcessMissing (μ : Measure (Seq Bool)) (w : Word) :=
  ShortestMissing (fun v=>0<μ (cylinder v 0)) w

theorem process_minimum_dimension (μ : Measure (Seq Bool)) [IsProbabilityMeasure μ]
    (hs : Stationary μ) (hd : OneDependent μ) {a : ℕ} (ha : 0<a) :
    ((ProcessMissing μ (run a) ∨ ProcessMissing μ (swap (run a))) →
      MinDim (processLaw μ hs hd) a) ∧
    ((ProcessMissing μ (mixed a) ∨ ProcessMissing μ (swap (mixed a))) →
      MinDim (processLaw μ hs hd) (a+1)) ∧
    ((ProcessMissing μ (alt a) ∨ ProcessMissing μ (swap (alt a))) →
      MinDim (processLaw μ hs hd) (a+1)) := by
  have he : (fun v=>0<μ (cylinder v 0))=occurs (processLaw μ hs hd) := by
    funext w
    exact propext (process_occurs hs hd w).symm
  unfold ProcessMissing
  rw [he]
  refine ⟨?_,?_,?_⟩
  · rintro (h|h)
    · exact (run_dim_both _ ha).1 h
    · exact (run_dim_both _ ha).2 h
  · rintro (h|h)
    · exact (mixed_dim_both _ ha).1 h
    · exact (mixed_dim_both _ ha).2 h
  · rintro (h|h)
    · exact (alt_dim_both _ a).1 h
    · exact (alt_dim_both _ a).2 h

#print axioms process_minimum_dimension
end BinaryTwoBlock
