import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
Basic conventions. The plane carries product Lebesgue measure. Coordinates are
Cartesian, and `br` is signed *twice* area. No assumptions about existence or
areas of special inscribed figures occur in the definition of a convex body.
-/
open Set
noncomputable section
namespace Soifer
abbrev Pt := ℝ × ℝ

def det (u v : Pt) : ℝ := u.1 * v.2 - u.2 * v.1
def br (a b c : Pt) : ℝ := det (b - a) (c - a)
def area (a b c : Pt) : ℝ := |br a b c| / 2

structure Body (K : Set Pt) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  full : (interior K).Nonempty

/-- An ordered enumeration of distinct points. Any subset can be listed in any order. -/
def Forces (K : Set Pt) (α : ℝ) (n : ℕ) : Prop :=
  ∀ p : Fin n → Pt, Function.Injective p → (∀ i, p i ∈ K) →
    ∃ i j k, i < j ∧ j < k ∧ area (p i) (p j) (p k) ≤ α

/-- The minimum in Definition 10.1. -/
def Threshold (K : Set Pt) (α : ℝ) (n : ℕ) : Prop :=
  IsLeast {m : ℕ | 0 < m ∧ Forces K α m} n

def Large {n : ℕ} (α : ℝ) (p : Fin n → Pt) :=
  ∀ i j k, i < j → j < k → 2 * α < |br (p i) (p j) (p k)|

theorem br_rot (a b c : Pt) : br b c a = br a b c := by
  simp [br, det]; ring

theorem br_flip (a b c : Pt) : br a c b = -br a b c := by
  simp [br, det]; ring

theorem Large.any {n : ℕ} {p : Fin n → Pt} {α : ℝ} (h : Large α p)
    {i j k : Fin n} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    2 * α < |br (p i) (p j) (p k)| := by
  rcases lt_or_gt_of_ne ij with a|a <;> rcases lt_or_gt_of_ne ik with b|b <;>
    rcases lt_or_gt_of_ne jk with c|c
  · exact h i j k a c
  · rw [br_flip, abs_neg]; exact h i k j b c
  · exact False.elim ((lt_trans a c).not_ge b.le)
  · rw [br_rot]; exact h k i j b a
  · rw [br_flip, br_rot, abs_neg]; exact h j i k a b
  · exact False.elim ((lt_trans c a).not_ge b.le)
  · rw [← br_rot]; exact h j k i c b
  · rw [br_flip, abs_neg, ← br_rot]; exact h k j i c a

def place (o u v q : Pt) : Pt := o + q.1 • u + q.2 • v

theorem br_place (o u v a b c : Pt) :
    br (place o u v a) (place o u v b) (place o u v c) = det u v * br a b c := by
  simp [br, det, place]; ring

theorem place_surj {o u v : Pt} (h : det u v ≠ 0) : Function.Surjective (place o u v) := by
  intro p
  refine ⟨(det (p-o) v / det u v, det u (p-o) / det u v), ?_⟩
  ext <;> simp [place] <;> field_simp [h] <;> simp [det] <;> ring

theorem cont_place (o u v : Pt) : Continuous (place o u v) :=
  (continuous_const.add (continuous_fst.smul continuous_const)).add
    (continuous_snd.smul continuous_const)

end Soifer
