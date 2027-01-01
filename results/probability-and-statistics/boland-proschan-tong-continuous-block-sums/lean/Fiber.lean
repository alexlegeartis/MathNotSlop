import Base
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open Set MeasureTheory ENNReal
open scoped BigOperators
noncomputable section
namespace BlockSums

def rect (r s : ℝ) : Set (V 2) := Icc ![-r,-s] ![r,s]

theorem rect_mem (r s : ℝ) (u : V 2) :
    u∈rect r s ↔ |u 0|≤r ∧ |u 1|≤s := by
  change ((![-r,-s] : V 2) ≤ u ∧ u ≤ ![r,s]) ↔ _
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨abs_le.mpr ⟨hl 0,hu 0⟩,abs_le.mpr ⟨hl 1,hu 1⟩⟩
  · rintro ⟨h0,h1⟩
    constructor <;> intro i <;> fin_cases i
    · exact (abs_le.mp h0).1
    · exact (abs_le.mp h1).1
    · exact (abs_le.mp h0).2
    · exact (abs_le.mp h1).2

theorem rect_meas (r s : ℝ) : MeasurableSet (rect r s) := isClosed_Icc.measurableSet

theorem rect_volume (r s : ℝ) (hr : 0≤r) (_hs : 0≤s) :
    volume (rect r s) = ENNReal.ofReal (4*r*s) := by
  rw [rect,Real.volume_Icc_pi,Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [← ENNReal.ofReal_mul (by linarith : 0≤r- -r)]
  congr 1
  ring

theorem rect_inter (t : ℝ) :
    rect (1+t) (1-t) ∩ rect (1-t) (1+t) =
      rect (1-|t|) (1-|t|) := by
  ext u
  simp only [Set.mem_inter_iff,rect_mem]
  by_cases ht : 0≤t
  · rw [abs_of_nonneg ht]
    constructor
    · rintro ⟨⟨_,h1⟩,⟨h2,_⟩⟩
      exact ⟨h2,h1⟩
    · rintro ⟨h0,h1⟩
      exact ⟨⟨by linarith,h1⟩,⟨h0,by linarith⟩⟩
  · rw [abs_of_neg (lt_of_not_ge ht)]
    constructor
    · rintro ⟨⟨h0,_⟩,⟨_,h1⟩⟩
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨h0,h1⟩
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem union_volume (t : ℝ) (ht : |t|≤1) :
    volume (rect (1+t) (1-t) ∪ rect (1-t) (1+t)) =
      ENNReal.ofReal (area t) := by
  have ht' := abs_le.mp ht
  have h1 := rect_volume (1+t) (1-t) (by linarith) (by linarith)
  have h2 := rect_volume (1-t) (1+t) (by linarith) (by linarith)
  have hi : volume (rect (1+t) (1-t) ∩ rect (1-t) (1+t)) =
      ENNReal.ofReal (4*(1-|t|)*(1-|t|)) := by
    rw [rect_inter,rect_volume _ _ (by linarith) (by linarith)]
  have he := measure_union_add_inter (μ:=volume) (rect (1+t) (1-t)) (rect_meas (1-t) (1+t))
  rw [h1,h2,hi] at he
  have hu : volume (rect (1+t) (1-t) ∪ rect (1-t) (1+t)) ≠ ∞ := by
    intro H
    rw [H,top_add] at he
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩ he.symm
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add hu ENNReal.ofReal_ne_top,ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top] at hr
  have hpos : 0≤4*(1+t)*(1-t) := mul_nonneg (by linarith) (by linarith)
  have hpos' : 0≤4*(1-t)*(1+t) := mul_nonneg (by linarith) (by linarith)
  have hip : 0≤4*(1-|t|)*(1-|t|) := mul_nonneg (by linarith) (by linarith)
  rw [ENNReal.toReal_ofReal hip,ENNReal.toReal_ofReal hpos,ENNReal.toReal_ofReal hpos'] at hr
  have hs : |t|^2=t^2 := sq_abs t
  have hr' : (volume (rect (1+t) (1-t) ∪ rect (1-t) (1+t))).toReal=area t := by
    unfold area
    nlinarith
  rw [← hr',ENNReal.ofReal_toReal hu]

def fiber (y : V 2) : Set (V 2) := {u | coord y u ∈ D}

theorem fiber_eq (y : V 2) :
    fiber y = if |c y|≤1 ∧ |a y|≤1 then
      rect (1+a y) (1-a y) ∪ rect (1-a y) (1+a y) else ∅ := by
  classical
  split
  next h =>
    ext u
    simp [fiber,coord_mem,h.1,rect_mem]
  next h =>
    ext u
    simp only [fiber,mem_ofPred_eq,coord_mem,mem_empty_iff_false,iff_false]
    rintro ⟨hc,⟨h0,h1⟩|⟨h0,h1⟩⟩ <;> apply h <;> refine ⟨hc,abs_le.mpr ⟨?_,?_⟩⟩ <;>
      linarith [abs_nonneg (u 0),abs_nonneg (u 1)]

theorem fiber_meas (y : V 2) : MeasurableSet (fiber y) := by
  rw [fiber_eq]
  split
  · exact (rect_meas _ _).union (rect_meas _ _)
  · exact MeasurableSet.empty

theorem fiber_volume (y : V 2) :
    volume (fiber y) = ENNReal.ofReal (128*g y) := by
  classical
  rw [fiber_eq]
  unfold g
  split
  next h =>
    rw [union_volume (a y) h.2]
    congr 1
    ring
  next h => simp

theorem fiber_integral (y : V 2) :
    (∫⁻ u : V 2, ENNReal.ofReal (f (coord y u))) = ENNReal.ofReal (g y) := by
  classical
  have he : (fun u : V 2 => ENNReal.ofReal (f (coord y u))) =
      (fiber y).indicator (fun _=>ENNReal.ofReal (1/128:ℝ)) := by
    ext u
    by_cases h : u∈fiber y
    · have h' : coord y u ∈ D := h
      simp [f,h,h']
    · have h' : coord y u ∉ D := h
      simp [f,h,h']
  rw [he,lintegral_indicator_const (fiber_meas y),fiber_volume]
  rw [← ENNReal.ofReal_mul (by positivity : 0≤(1/128:ℝ))]
  congr 1
  ring
end BlockSums
