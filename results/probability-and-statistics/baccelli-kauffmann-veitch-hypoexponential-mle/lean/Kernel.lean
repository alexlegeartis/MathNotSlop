import Base
import Truncated
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Arithmetic
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace BKV
noncomputable section
abbrev Sample (k : ℕ) := Fin k → ℝ
def waiting {k : ℕ} (r : Fin k→ℝ) (z : Sample k) : ℝ := ∑ i, r i*z i
def cut (a x y : ℝ) : ℝ := if y≤x then Real.exp (a*y) else 0
def indicator (x y : ℝ) : ℝ := if y≤x then 1 else 0
variable {k : ℕ} (μ : Measure (Sample k)) [IsProbabilityMeasure μ]
/-- Ordinary independent unit exponential coordinates.  The marginal and
    product properties are the definition by density and the product integral
    formula; noAtom records the elementary atomless convolution property
    (unless the linear combination is identically zero, which has no atom
    at a positive point). -/
structure UnitExpLaw : Prop where
  nn : ∀ᵐ z ∂μ, ∀ i, 0≤z i
  marginal : ∀ (i : Fin k) (f : ℝ→ℝ), Measurable f → (∃ C : ℝ,∀ t, |f t|≤C) →
    (∫ z, f (z i) ∂μ) = ∫ t in Ioi (0:ℝ), f t*Real.exp (-t)
  independent : ∀ f : Fin k→ℝ→ℝ, (∀ i, Measurable (f i)) →
    (∀ i, ∃ C : ℝ,∀ t,|f i t|≤C) →
    (∫ z, ∏ i, f i (z i) ∂μ)=∏ i,(∫ z,f i (z i) ∂μ)
  noAtom : ∀ (r : Fin k→ℝ) (x : ℝ), (∀ i,0≤r i) → 0<x → ∀ᵐ z ∂μ, waiting r z≠x
def density (p : Param k) (x : ℝ) : ℝ :=
  if 0<x then p.1*Real.exp (-p.1*x)*(∫ z,cut p.1 x (waiting p.2 z) ∂μ) else 0
lemma waiting_cont (r : Fin k→ℝ) : Continuous (waiting r) := by
  unfold waiting
  fun_prop
lemma cut_meas (a x : ℝ) : Measurable (cut a x) := by
  unfold cut
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) measurable_const
lemma ind_meas (x : ℝ) : Measurable (indicator x) := by
  unfold indicator
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const
lemma cut_nonneg (a x y : ℝ) : 0≤cut a x y := by unfold cut; split <;> positivity
lemma cut_le {a x y : ℝ} (ha : 0≤a) : cut a x y≤Real.exp (a*x) := by
  unfold cut
  split
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ‹_› ha)
  · positivity
lemma cut_abs_le {a x y : ℝ} (ha : 0≤a) : |cut a x y|≤Real.exp (a*x) := by
  rw [abs_of_nonneg (cut_nonneg _ _ _)]
  exact cut_le ha
lemma cut_int {a x : ℝ} (ha : 0≤a) {f : Sample k→ℝ} (hf : Measurable f) :
    Integrable (fun z => cut a x (f z)) μ := by
  exact (integrable_const (Real.exp (a*x))).mono' ((cut_meas a x).comp hf).aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using cut_abs_le (y:=f z) (x:=x) ha)
lemma ind_nonneg (x y : ℝ) : 0 ≤ indicator x y := by unfold indicator; split <;> norm_num
lemma ind_le (x y : ℝ) : indicator x y≤1 := by unfold indicator; split <;> norm_num
lemma ind_abs (x y : ℝ) : |indicator x y|≤1 := by
  rw [abs_of_nonneg (ind_nonneg _ _)]; exact ind_le _ _
lemma marginal_ind (hμ : UnitExpLaw μ) (i : Fin k) {x : ℝ} (hx : 0≤x) :
    (∫ z, indicator x (z i) ∂μ)=1-Real.exp (-x) := by
  rw [hμ.marginal i (indicator x) (ind_meas x) ⟨1,ind_abs x⟩]
  have h : (fun t : ℝ => indicator x t*Real.exp (-t))=(Iic x).indicator (fun t => Real.exp (-t)) := by
    funext t
    by_cases ht : t≤x <;> simp [indicator,Set.indicator,ht]
  rw [h,setIntegral_indicator measurableSet_Iic]
  have he : Ioi (0:ℝ)∩Iic x=Ioc 0 x := rfl
  rw [he,←intervalIntegral.integral_of_le hx]
  calc
    _ = (-Real.exp (-x))-(-Real.exp (-0)) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t _
        convert (((hasDerivAt_id' t).neg).exp.neg) using 1 <;> simp [Pi.neg_def]
      · exact (show Continuous (fun t : ℝ => Real.exp (-t)) by fun_prop).intervalIntegrable _ _
    _ = _ := by simp; ring
lemma marginal_cut (hμ : UnitExpLaw μ) (i : Fin k) {a r x : ℝ}
    (ha : 0<a) (hr : 0≤r) (hx : 0<x) (har : a*r≤1) :
    (∫ z, cut a x (r*z i) ∂μ)≤1+a*x := by
  rcases hr.eq_or_lt with he|hr
  · subst r
    simp [cut,hx.le,(mul_pos ha hx).le]
  · have hm : Measurable (fun t : ℝ => cut a x (r*t)) :=
      (cut_meas a x).comp (by fun_prop)
    rw [hμ.marginal i _ hm ⟨Real.exp (a*x),fun t => cut_abs_le (y:=r*t) ha.le⟩]
    have h : (fun t : ℝ => cut a x (r*t)*Real.exp (-t)) =
        (Iic (x/r)).indicator (fun t => Real.exp ((a*r-1)*t)) := by
      funext t
      have hh : r*t≤x ↔ t≤x/r := by rw [le_div_iff₀ hr,mul_comm]
      by_cases ht : t≤x/r
      · rw [cut,if_pos (hh.2 ht),Set.indicator_of_mem (show t∈Iic (x/r) from ht),←Real.exp_add]
        congr 1 <;> ring
      · rw [cut,if_neg (fun h => ht (hh.1 h)),Set.indicator_of_notMem (show t∉Iic (x/r) from ht),zero_mul]
    rw [h,setIntegral_indicator measurableSet_Iic]
    have he : Ioi (0:ℝ)∩Iic (x/r)=Ioc 0 (x/r) := rfl
    rw [he,←intervalIntegral.integral_of_le (div_pos hx hr).le]
    exact truncated_moment hr ha hx har
end
end BKV
