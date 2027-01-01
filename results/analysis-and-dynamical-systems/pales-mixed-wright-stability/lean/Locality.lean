import Rotation
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Choose

noncomputable section
namespace MixedWright
open Set

/-- Relative local boundedness, without requiring continuity or measurability. -/
def LocallyBoundedOn (I : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∃ r C : ℝ, 0 < r ∧
    ∀ z ∈ I, dist z x < r → |u z| ≤ C

theorem segmentBounded_of_local {I : Set ℝ} {u : ℝ → ℝ}
    (hI : Convex ℝ I) (hu : LocallyBoundedOn I u) : SegmentBounded I u := by
  classical
  intro a ha b hb hab
  let S := Icc a b
  have hsub : S ⊆ I := hI.ordConnected.out ha hb
  have H : ∀ x : S, ∃ r C : ℝ, 0 < r ∧
    ∀ z ∈ I, dist z (x:ℝ) < r → |u z| ≤ C := fun x => hu x (hsub x.property)
  choose r C hr hC using H
  let U : S → Set ℝ := fun x => Metric.ball (x:ℝ) (r x)
  have hc : IsCompact S := ConditionallyCompleteLinearOrder.isCompact_Icc a b
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U (fun x => Metric.isOpen_ball) (by
    intro x hx
    apply mem_iUnion.mpr
    exact ⟨⟨x,hx⟩,by simpa [U] using hr ⟨x,hx⟩⟩)
  obtain ⟨B,hB⟩ := (t.finite_toSet.image C).bddAbove
  refine ⟨B,?_⟩
  intro x hx
  obtain ⟨y,hyt,hy⟩ := mem_iUnion₂.mp (ht hx)
  have hCB : C y ≤ B := hB ⟨y,hyt,rfl⟩
  exact (hC y x (hsub hx) hy).trans hCB

theorem local_of_segmentBounded {I : Set ℝ} {u : ℝ → ℝ}
    (hI : IsOpen I) (hu : SegmentBounded I u) : LocallyBoundedOn I u := by
  intro x hx
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp hI x hx
  let r := e/2
  have hr : 0 < r := by dsimp [r]; linarith
  have hends : ∀ z : ℝ, |z-x| ≤ r → z ∈ I := by
    intro z hz
    apply hball
    change dist z x < e
    rw [Real.dist_eq]
    dsimp [r] at hz
    linarith
  have hl := hends (x-r) (by rw [show x-r-x= -r by ring,abs_neg,abs_of_pos hr])
  have hh := hends (x+r) (by rw [show x+r-x=r by ring,abs_of_pos hr])
  obtain ⟨C,hC⟩ := hu (x-r) hl (x+r) hh (by linarith)
  refine ⟨r,C,hr,?_⟩
  intro z hz hzdist
  rw [Real.dist_eq] at hzdist
  have hza := abs_le.mp hzdist.le
  exact hC z ⟨by linarith [hza.1],by linarith [hza.2]⟩

theorem segmentBounded_iff_locallyBounded {I : Set ℝ} {u : ℝ → ℝ}
    (ho : IsOpen I) (hc : Convex ℝ I) :
    SegmentBounded I u ↔ LocallyBoundedOn I u :=
  ⟨local_of_segmentBounded ho,segmentBounded_of_local hc⟩

/-- The note's general Lemma 1 in its literal local-boundedness form. -/
theorem chord_rotation_locally_bounded {I : Set ℝ} {u : ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hu : LocallyBoundedOn I u) (hE : GoodError E) (hD : DifferenceBound I u E)
    {a h k : ℝ} (ha : a ∈ I) (hb : a+h+k ∈ I) (hh : 0 < h) (hk : 0 < k)
    (hI : Convex ℝ I) :
    u (a+h) ≤ (1-h/(h+k))*u a+(h/(h+k))*u (a+h+k)+E h k :=
  chord_rotation (segmentBounded_of_local hI hu) hE hD ha hb hh hk hI

#print axioms segmentBounded_of_local
#print axioms local_of_segmentBounded
#print axioms segmentBounded_iff_locallyBounded
#print axioms chord_rotation_locally_bounded
end MixedWright
