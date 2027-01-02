import Core
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Hull
open Set MeasureTheory
noncomputable section
namespace GreedyCut
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def toEuclid (p : Pt) : Plane := WithLp.toLp 2 ![p.1,p.2]
def region {n : ℕ} (v : Fin n → Pt) := convexHull ℝ (range v)
def areaR (K : Set Pt) : ℝ := (volume K).toReal
def perR (K : Set Pt) : ℝ :=
  ((Measure.hausdorffMeasure 1 : Measure Plane) (toEuclid '' frontier K)).toReal
lemma metric_eq (x y : Pt) : dist (toEuclid x) (toEuclid y) = Real.sqrt (lenSq x y) := by
  have h : dist (toEuclid x) (toEuclid y)^2 = lenSq x y := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [toEuclid, Real.dist_eq, sq_abs, lenSq]
  rw [← h, Real.sqrt_sq_eq_abs, abs_of_nonneg dist_nonneg]
def bodyR (K : Set Pt) := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty
structure SplitR (K A B : Set Pt) (x y : Pt) : Prop where
  parent : bodyR K
  left : bodyR A
  right : bodyR B
  cover : A ∪ B = K
  seam : A ∩ B = segment ℝ x y
  apart : Disjoint (interior A) (interior B)
  area : areaR A + areaR B = areaR K
  per : perR A + perR B = perR K + 2 * dist (toEuclid x) (toEuclid y)
structure ThirdsR (K A B C : Set Pt) : Prop where
  bodies : bodyR A ∧ bodyR B ∧ bodyR C
  cover : A ∪ (B ∪ C) = K
  apart : Disjoint (interior A) (interior B) ∧ Disjoint (interior A) (interior C) ∧
    Disjoint (interior B) (interior C)
  areas : areaR A = areaR K / 3 ∧ areaR B = areaR K / 3 ∧ areaR C = areaR K / 3
variable {K A B C R : Set Pt} {x y z w : Pt}
lemma thirdsR (p : SplitR K A R x y) (q : SplitR R B C z w)
    (a : areaR A = areaR K / 3) (b : areaR B = areaR R / 2) :
    ThirdsR K A B C := by
  have hB : B ⊆ R := q.cover ▸ (show B ⊆ B ∪ C from subset_union_left)
  have hC : C ⊆ R := q.cover ▸ (show C ⊆ B ∪ C from subset_union_right)
  exact ⟨⟨p.left,q.left,q.right⟩, by rw [q.cover,p.cover],
    ⟨p.apart.mono_right (interior_mono hB),p.apart.mono_right (interior_mono hC),q.apart⟩,
    ⟨a,by linarith [p.area],by linarith [p.area,q.area]⟩⟩
lemma perimeterR (p : SplitR K A R x y) (q : SplitR R B C z w) :
    perR A + perR B + perR C =
      perR K + 2 * (Real.sqrt (lenSq x y) + Real.sqrt (lenSq z w)) := by
  rw [← metric_eq, ← metric_eq]
  linarith [p.per,q.per]
def admissibleR (K : Set Pt) (a : ℝ) (x y : Pt) :=
  ∃ A B, SplitR K A B x y ∧ areaR A = a
def longestR (K : Set Pt) (a : ℝ) (x y : Pt) :=
  admissibleR K a x y ∧ ∀ u v, admissibleR K a u v →
    dist (toEuclid u) (toEuclid v) ≤ dist (toEuclid x) (toEuclid y)
lemma longest_iff_table {a : ℝ} (T : Pt → Pt → Prop)
    (bridge : ∀ u v, admissibleR K a u v ↔ T u v) :
    longestR K a x y ↔ T x y ∧ ∀ u v, T u v → lenSq u v ≤ lenSq x y := by
  have d (u v : Pt) : 0 ≤ lenSq u v := by unfold lenSq; positivity
  unfold longestR
  simp only [bridge,metric_eq,Real.sqrt_le_sqrt_iff (d x y)]
lemma improveR {A' B' C' R' : Set Pt} {x' y' z' w' : Pt}
    (p : SplitR K A R x y) (q : SplitR R B C z w)
    (p' : SplitR K A' R' x' y') (q' : SplitR R' B' C' z' w')
    (h : Real.sqrt (lenSq x y) + Real.sqrt (lenSq z w) <
         Real.sqrt (lenSq x' y') + Real.sqrt (lenSq z' w')) :
    perR A + perR B + perR C < perR A' + perR B' + perR C' := by
  rw [perimeterR p q, perimeterR p' q']
  linarith
end GreedyCut
