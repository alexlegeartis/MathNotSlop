import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Set Filter
open scoped Topology
namespace BK
noncomputable section

lemma tanh_le_iff {a b : ℝ} : Real.tanh a ≤ Real.tanh b ↔ a ≤ b := by
  have ha : Real.tanh a ∈ Ioo (-1 : ℝ) 1 := ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩
  have hb : Real.tanh b ∈ Ioo (-1 : ℝ) 1 := ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩
  rw [← Real.artanh_le_artanh_iff ha hb,Real.artanh_tanh,Real.artanh_tanh]
lemma tanh_lt_iff {a b : ℝ} : Real.tanh a < Real.tanh b ↔ a < b := by
  have ha : Real.tanh a ∈ Ioo (-1 : ℝ) 1 := ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩
  have hb : Real.tanh b ∈ Ioo (-1 : ℝ) 1 := ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩
  rw [← Real.artanh_lt_artanh_iff ha hb,Real.artanh_tanh,Real.artanh_tanh]
lemma tanh_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ Real.tanh a := by
  simpa only [Real.tanh_zero] using tanh_le_iff.mpr ha
lemma tanh_pos {a : ℝ} (ha : 0 < a) : 0 < Real.tanh a := by
  simpa only [Real.tanh_zero] using tanh_lt_iff.mpr ha
lemma le_tanh_of_artanh_le {u a : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (h : Real.artanh u ≤ a) : u ≤ Real.tanh a := by
  have hh := tanh_le_iff.mpr h
  rwa [Real.tanh_artanh ⟨by linarith,hu'⟩] at hh
lemma artanh_le_of_le_tanh {u a : ℝ} (hu : 0 ≤ u) (h : u ≤ Real.tanh a) : Real.artanh u ≤ a := by
  rw [← Real.artanh_tanh a]
  exact Real.artanh_le_artanh (by linarith) (Real.tanh_lt_one _) h

lemma artanh_formula {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    Real.artanh x = (Real.log (1+x)-Real.log (1-x))/2 := by
  rw [Real.artanh_eq_half_log (Ioo_subset_Icc_self hx),Real.log_div]
  · ring
  · linarith [hx.1]
  · linarith [hx.2]

lemma artanh_deriv {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt Real.artanh (1/(1-x^2)) x := by
  have h₁ : HasDerivAt (fun t : ℝ => Real.log (1+t)) (1/(1+x)) x := by
    have hh := ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).log (show 1+x ≠ 0 by linarith [hx.1])
    simpa using hh
  have h₂ : HasDerivAt (fun t : ℝ => Real.log (1-t)) (-1/(1-x)) x := by
    have hh := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).log (show 1-x ≠ 0 by linarith [hx.2])
    simpa using hh
  have he : (1/(1+x)-(-1/(1-x)))/2 = (1/(1-x^2)) := by
    have hpos : 0 < 1-x^2 := by nlinarith [mul_pos (show 0<1-x by linarith [hx.2]) (show 0<1+x by linarith [hx.1])]
    field_simp [show 1+x ≠ 0 by linarith [hx.1],show 1-x ≠ 0 by linarith [hx.2],hpos.ne']
    <;> ring
  have hh := (h₁.sub h₂).div_const 2
  rw [he] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  exact artanh_formula ht

lemma artanh_convex : ConvexOn ℝ (Ico 0 1 : Set ℝ) Real.artanh := by
  have hD : Convex ℝ (Ico (0:ℝ) 1) := convex_Ico _ _
  apply MonotoneOn.convexOn_of_deriv hD
  · intro x hx
    exact (artanh_deriv (show x ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [hx.1],hx.2⟩)).continuousAt.continuousWithinAt
  · intro x hx
    have hx' := interior_subset hx
    exact (artanh_deriv (show x ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [hx'.1],hx'.2⟩)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' := interior_subset hx
    have hy' := interior_subset hy
    rw [(artanh_deriv (show x ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [hx'.1],hx'.2⟩)).deriv,
      (artanh_deriv (show y ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [hy'.1],hy'.2⟩)).deriv]
    have hp : 0 < 1-y^2 := by nlinarith [hy'.1,hy'.2]
    have hq : 1-y^2 ≤ 1-x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx'.1 hy'.1)]
    exact one_div_le_one_div_of_le hp hq

lemma artanh_scale {l r : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) (hr : 0 ≤ r) (hr' : r < 1) :
    Real.artanh (l*r) ≤ l*Real.artanh r := by
  have h := artanh_convex.2 (show r ∈ Ico (0:ℝ) 1 from ⟨hr,hr'⟩)
    (show (0:ℝ) ∈ Ico (0:ℝ) 1 by norm_num) hl (sub_nonneg.mpr hl') (show l+(1-l)=1 by ring)
  simpa [smul_eq_mul] using h

#print axioms tanh_le_iff
#print axioms artanh_scale
end
end BK
