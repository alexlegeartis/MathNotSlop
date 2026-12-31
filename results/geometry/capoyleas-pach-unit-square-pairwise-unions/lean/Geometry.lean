import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
namespace Squares
open Set MeasureTheory
open scoped ENNReal

abbrev Point := ℝ × ℝ
def rect (x X y Y : ℝ) : Set Point := Icc x X ×ˢ Icc y Y
def square (p : Point) : Set Point := rect p.1 (p.1+1) p.2 (p.2+1)
def area (s : Set Point) : ℝ := volume.real s

theorem rect_area (x X y Y : ℝ) :
    area (rect x X y Y) = max (X-x) 0 * max (Y-y) 0 := by
  simp only [area, rect, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
    ENNReal.toReal_mul, Real.volume_Icc, ENNReal.toReal_ofReal']

theorem rect_finite (x X y Y : ℝ) : volume (rect x X y Y) ≠ ∞ := by
  rw [rect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem rect_measurable (x X y Y : ℝ) : MeasurableSet (rect x X y Y) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem rect_inter (x X y Y u U v V : ℝ) :
    rect x X y Y ∩ rect u U v V = rect (max x u) (min X U) (max y v) (min Y V) := by
  rw [rect, rect, rect, prod_inter_prod, Icc_inter_Icc, Icc_inter_Icc]

theorem square_area (p : Point) : area (square p) = 1 := by
  rw [square, rect_area]
  have hx : p.1+1-p.1 = 1 := by ring
  have hy : p.2+1-p.2 = 1 := by ring
  rw [hx,hy]
  norm_num

theorem square_finite (p : Point) : volume (square p) ≠ ∞ :=
  rect_finite _ _ _ _

theorem square_measurable (p : Point) : MeasurableSet (square p) :=
  rect_measurable _ _ _ _

def overlap (p q : Point) : ℝ := area (square p ∩ square q)
def pair (p q : Point) : ℝ := area (square p ∪ square q)
def triple (p q r : Point) : ℝ := area (square p ∩ square q ∩ square r)
def total (p q r : Point) : ℝ := area (square p ∪ square q ∪ square r)

theorem pair_formula (p q : Point) : pair p q = 2 - overlap p q := by
  have h := measureReal_union_add_inter (μ := (volume : Measure Point))
    (s := square p) (square_measurable q) (square_finite p) (square_finite q)
  change pair p q + overlap p q = area (square p) + area (square q) at h
  rw [square_area, square_area] at h
  linarith

theorem total_formula (p q r : Point) :
    total p q r = 3-overlap p q-overlap p r-overlap q r+triple p q r := by
  have h₁ := measureReal_union_add_inter (μ := (volume : Measure Point))
    (s := square p ∪ square q) (square_measurable r)
    (measure_union_ne_top (square_finite p) (square_finite q)) (square_finite r)
  have f₁ : volume (square p ∩ square r) ≠ ∞ :=
    ne_top_of_le_ne_top (square_finite p) (measure_mono inter_subset_left)
  have f₂ : volume (square q ∩ square r) ≠ ∞ :=
    ne_top_of_le_ne_top (square_finite q) (measure_mono inter_subset_left)
  have h₂ := measureReal_union_add_inter (μ := (volume : Measure Point))
    (s := square p ∩ square r) ((square_measurable q).inter (square_measurable r)) f₁ f₂
  rw [union_inter_distrib_right] at h₁
  have hs : (square p ∩ square r) ∩ (square q ∩ square r) =
      square p ∩ square q ∩ square r := by
    ext x; simp only [mem_inter_iff]; tauto
  rw [hs] at h₂
  change total p q r + area ((square p ∩ square r) ∪ (square q ∩ square r)) =
    pair p q + area (square r) at h₁
  change area ((square p ∩ square r) ∪ (square q ∩ square r)) + triple p q r =
    overlap p r + overlap q r at h₂
  rw [pair_formula, square_area] at h₁
  linarith

theorem pair_symm (p q : Point) : pair p q = pair q p := by
  unfold pair
  rw [Set.union_comm]

theorem pair_self (p : Point) : pair p p = 1 := by
  unfold pair
  rw [Set.union_self, square_area]

end Squares
