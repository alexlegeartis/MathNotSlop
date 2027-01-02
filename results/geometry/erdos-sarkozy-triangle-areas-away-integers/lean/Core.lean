import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic
namespace TriangleArea
open Set Filter Topology
noncomputable section
abbrev Pt := ℝ×ℝ
def det (x y : Pt) : ℝ := x.1*y.2-x.2*y.1
def signed (x y z : Pt) : ℝ := (det x y+det y z+det z x)/2
def area (x y z : Pt) : ℝ := |signed x y z|
def radius (x : Pt) : ℝ := Real.sqrt (x.1^2+x.2^2)
/-- Strict distance from every integer, equivalent to strict distance from the nearest integer. -/
def Away (e x : ℝ) : Prop := ∀ n : ℤ, e < |x-(n:ℝ)|
def Good {ι : Type*} (e : ℝ) (P : ι→Pt) : Prop :=
  ∀ i j k, i≠j → j≠k → k≠i → Away e (area (P i) (P j) (P k))
def Witness (e N : ℝ) (n : ℕ) : Prop :=
  ∃ P : Fin n→Pt, Function.Injective P ∧ (∀ i,radius (P i)≤N) ∧ Good e P
noncomputable def extremal (e N : ℝ) : ℕ := sSup {n | Witness e N n}
lemma det_rev (x y : Pt) : det y x= -det x y := by unfold det; ring
lemma signed_swap (x y z : Pt) : signed y x z= -signed x y z := by unfold signed det; ring
lemma signed_cyc (x y z : Pt) : signed y z x=signed x y z := by unfold signed; ring
lemma area_swap (x y z : Pt) : area y x z=area x y z := by rw [area,signed_swap,abs_neg,area]
lemma area_cyc (x y z : Pt) : area y z x=area x y z := by rw [area,signed_cyc,area]
lemma away_neg {e x : ℝ} (h : Away e x) : Away e (-x) := by
  intro n
  have H := h (-n)
  rw [Int.cast_neg] at H
  rw [show -x-(n:ℝ)= -(x-(-(n:ℝ))) by ring,abs_neg]
  exact H
lemma away_abs {e x : ℝ} (h : Away e x) : Away e |x| := by
  rcases le_or_gt 0 x with hx|hx
  · rwa [abs_of_nonneg hx]
  · rw [abs_of_neg hx]
    exact away_neg h
lemma away_shift {e x : ℝ} (h : Away e x) (m : ℤ) : Away e (x+m) := by
  intro n
  have H := h (n-m)
  rw [Int.cast_sub] at H
  rwa [show x+(m:ℝ)-n=x-((n:ℝ)-m) by ring]
lemma away_approx {e t x y : ℝ} (h : ∀ n : ℤ, t≤|x-(n:ℝ)|)
    (hy : |y-x|<t-e) : Away e y := by
  intro n
  have H := h n
  have H' := abs_add_le (x-y) (y-(n:ℝ))
  rw [show x-y+(y-(n:ℝ))=x-n by ring,abs_sub_comm x y] at H'
  linarith
lemma half_sep (n : ℤ) : (1/2:ℝ) ≤ |1/2-(n:ℝ)| := by
  by_cases h : n≤0
  · have hh : (n:ℝ)≤0 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have h' : (1:ℤ)≤n := by omega
    have hh : (1:ℝ)≤n := by exact_mod_cast h'
    rw [abs_of_nonpos (by linarith)]
    linarith
lemma half_away {e x : ℝ} (h : |x-1/2|<1/2-e) : Away e x :=
  away_approx half_sep h
lemma radius_le (x : Pt) : radius x ≤ |x.1|+|x.2| := by
  unfold radius
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith [abs_mul_abs_self x.1,abs_mul_abs_self x.2,abs_nonneg x.1,abs_nonneg x.2,
    mul_nonneg (abs_nonneg x.1) (abs_nonneg x.2)]
lemma coordinate_le {x : Pt} {N : ℝ} (h : radius x≤N) : |x.1|≤N ∧ |x.2|≤N := by
  have h0 : 0≤N := (Real.sqrt_nonneg _).trans h
  have H : x.1^2+x.2^2≤N^2 := (Real.sqrt_le_iff.mp h).2
  constructor
  · nlinarith [abs_mul_abs_self x.1,abs_nonneg x.1,sq_nonneg x.2]
  · nlinarith [abs_mul_abs_self x.2,abs_nonneg x.2,sq_nonneg x.1]
lemma area_swap23 (x y z : Pt) : area x z y=area x y z := by
  unfold area
  rw [show signed x z y = -signed x y z by unfold signed det; ring,abs_neg]
lemma area_reverse (x y z : Pt) : area z y x=area x y z := by
  unfold area
  rw [show signed z y x = -signed x y z by unfold signed det; ring,abs_neg]
lemma good_sorted {P : ℕ→Pt} {e : ℝ}
    (h : ∀ i j k, i<j → j<k → Away e (area (P i) (P j) (P k))) : Good e P := by
  intro i j k h1 h2 h3
  rcases lt_or_gt_of_ne h1 with hij|hji
  · rcases lt_or_gt_of_ne h2 with hjk|hkj
    · exact h i j k hij hjk
    · rcases lt_or_gt_of_ne h3 with hki|hik
      · rw [area_cyc (P k) (P i) (P j)]
        exact h k i j hki hij
      · rw [area_swap23 (P i) (P k) (P j)]
        exact h i k j hik hkj
  · rcases lt_or_gt_of_ne h3 with hki|hik
    · rcases lt_or_gt_of_ne h2 with hjk|hkj
      · rw [←area_cyc (P i) (P j) (P k)]
        exact h j k i hjk hki
      · rw [area_reverse (P k) (P j) (P i)]
        exact h k j i hkj hji
    · rw [area_swap (P j) (P i) (P k)]
      exact h j i k hji hik
end
end TriangleArea
