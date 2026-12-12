import CellResult
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set intervalIntegral

namespace BusemannCertificate

def term (i : Nat) : ℚ :=
  let (a,b,c) := qrows[i]!
  ((6*a+3*b+2*c : Int) : ℚ)

theorem quad_integral (A B C : ℝ) :
    (∫ t in (0:ℝ)..1, A + B*t + C*t^2) = A + B/2 + C/3 := by
  have ha : IntervalIntegrable (fun _ : ℝ => A) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have hb : IntervalIntegrable (fun t : ℝ => B*t) MeasureTheory.volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun t : ℝ => C*t^2) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  rw [integral_add (ha.add hb) hc, integral_add ha hb, integral_const, integral_const_mul,
    integral_const_mul, integral_id, integral_pow]
  norm_num
  ring

theorem qrow_integral (i : Nat) :
    (∫ t in (0:ℝ)..1, value (qrow i) t) = (term i : ℝ)/(6*10^8) := by
  unfold qrow term
  rcases qrows[i]! with ⟨A,B,C⟩
  simp only [value,castList,List.map_cons,List.map_nil,eval,Rat.cast_div,Rat.cast_intCast,
    Rat.cast_pow,Rat.cast_ofNat,mul_zero,add_zero]
  have hel : (fun t : ℝ => (A : ℝ)/10^8 + t * ((B : ℝ)/10^8 + t * ((C : ℝ)/10^8))) =
      fun t : ℝ => (A : ℝ)/10^8 + ((B : ℝ)/10^8)*t + ((C : ℝ)/10^8)*t^2 := by
    funext t
    ring
  simp only [hel,quad_integral,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  ring

theorem cell_int (F : ℝ → ℝ) (i : Nat) (hi : i < 128)
    (it : IntervalIntegrable (fun u : ℝ => F ((i : ℝ)/128 + u/128)) MeasureTheory.volume 0 1)
    (ub : ∀ u ∈ Icc (0:ℝ) 1, F ((i : ℝ)/128 + u/128) ≤
      value (qrow i) u) :
    (∫ x in (i : ℝ)/128..((i+1 : Nat):ℝ)/128, F x) ≤ (term i : ℝ)/(6*10^8*128) := by
  have hq : IntervalIntegrable (fun t : ℝ => value (qrow i) t) MeasureTheory.volume 0 1 := by
    unfold qrow
    rcases qrows[i]! with ⟨A,B,C⟩
    simp only [value,castList,List.map_cons,List.map_nil,eval,mul_zero,add_zero]
    apply Continuous.intervalIntegrable
    fun_prop
  have hu := integral_mono_on (by norm_num : (0:ℝ) ≤ 1) it hq ub
  rw [qrow_integral] at hu
  have y := intervalIntegral.inv_mul_integral_comp_add_div (a:=0) (b:=1) (f:=F) 128 ((i : ℝ)/128)
  simp only [zero_div,add_zero] at y
  have hb : (((i+1 : Nat):ℝ)/128) = (i : ℝ)/128 + 1/128 := by push_cast; ring
  rw [hb, ← y]
  linarith

end BusemannCertificate
#print axioms BusemannCertificate.cell_int

namespace BusemannCertificate
open Set intervalIntegral

theorem eval_continuous (p : List ℝ) : Continuous (fun x : ℝ => eval x p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

noncomputable def fupper (x : ℝ) : ℝ := value Num x / value Den x

theorem sum_terms_eq : (∑ i ∈ Finset.range 128, term i) / (6*10^8*128) = quadrature := by
  unfold quadrature
  rw [← List.toFinset_range 128, List.sum_toFinset term (List.nodup_range)]
  rfl

theorem upper_integral : (∫ x in (0:ℝ)..1, fupper x) < 9997/10000 := by
  let a := fun k : ℕ => (k : ℝ)/128
  have ha (k : ℕ) : a k ≤ a (k+1) := by
    dsimp [a]
    push_cast
    linarith
  have localpos (i : ℕ) (hi : i < 128) (x : ℝ) (hx : x ∈ Icc (a i) (a (i+1))) :
      0 < value Den x := by
    let u : ℝ := 128*x-i
    rcases hx with ⟨hl,hh⟩
    dsimp [a] at hl hh
    push_cast at hh
    have h0 : 0 ≤ u := by dsimp [u]; linarith
    have h1 : u ≤ 1 := by dsimp [u]; linarith
    have e : (i : ℝ)/128 + u/128 = x := by dsimp [u]; ring
    have H := (concreteCell i hi u h0 h1).2.2.2.1
    rwa [e] at H
  have hfcont (i : ℕ) (hi : i < 128) : ContinuousOn fupper (Icc (a i) (a (i+1))) := by
    apply (eval_continuous (castList Num)).continuousOn.div
      (eval_continuous (castList Den)).continuousOn
    intro x hx
    exact (localpos i hi x hx).ne'
  have hfint (i : ℕ) (hi : i < 128) : IntervalIntegrable fupper MeasureTheory.volume (a i) (a (i+1)) := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le (ha i)] using hfcont i hi
  have he (i : ℕ) (hi : i < 128) : (∫ x in a i..a (i+1),fupper x) ≤ (term i : ℝ)/(6*10^8*128) := by
    apply cell_int fupper i hi
    · apply ContinuousOn.intervalIntegrable
      simp only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
      apply (hfcont i hi).comp (continuousOn_const.add (continuous_id.div_const 128).continuousOn)
      intro u hu
      rcases hu with ⟨h0,h1⟩
      change ((i : ℝ)/128 + u/128) ∈ Icc (a i) (a (i+1))
      constructor <;> dsimp [a] <;> push_cast <;> linarith
    · intro u hu
      exact (concreteCell i hi u hu.1 hu.2).2.2.2.2
  have sumEq := sum_integral_adjacent_intervals hfint
  have hcast : ((quadrature : ℚ) : ℝ) = (∑ i ∈ Finset.range 128, (term i : ℝ)/(6*10^8*128)) := by
    rw [← sum_terms_eq,Rat.cast_div,Rat.cast_sum, ← Finset.sum_div]
    norm_num
  have qlt : ((quadrature : ℚ) : ℝ) < 9997/10000 := by
    have h : (quadrature : ℝ) < ((9997/10000 : ℚ) : ℝ) := Rat.cast_lt.mpr exact_quadrature.2
    simpa using h
  have upper := Finset.sum_le_sum (fun i (hi : i ∈ Finset.range 128) => he i (Finset.mem_range.mp hi))
  rw [sumEq, ← hcast] at upper
  have a0 : a 0 = 0 := by norm_num [a]
  have a1 : a 128 = 1 := by norm_num [a]
  rw [a0,a1] at upper
  exact upper.trans_lt qlt

end BusemannCertificate
#print axioms BusemannCertificate.upper_integral
