import HSeries
import Limits
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
open Set Filter Topology
namespace GuoQi
noncomputable section
set_option backward.isDefEq.respectTransparency false

def psi (x : ℝ) : ℝ := deriv Real.Gamma x / Real.Gamma x
abbrev gamma := Real.eulerMascheroniConstant

def coeff (i : ℕ) : ℝ := (-1:ℝ)^(i+1)*(i.factorial:ℝ)
/-- Classical DLMF 5.7.6 and the Basel special value 5.15.1, 5.4.12.
    Only the series representation, not any monotonicity or curvature. -/
structure DigammaInput : Prop where
  series : ∀ x : ℝ, -1<x → x≠0 → psi x = -gamma-x⁻¹-D x
  basel : R 2 0 = Real.pi^2/6

lemma psi_prime (dg : DigammaInput) {x : ℝ} (hx : -1<x) (hn : x≠0) :
    HasDerivAt psi ((x^2)⁻¹+R 2 x) x := by
  have A := (hasDerivAt_id' x).inv hn
  have B := (A.const_sub (-gamma)).sub (dD hx)
  have E : HasDerivAt (fun y : ℝ => -gamma-y⁻¹-D y) ((x^2)⁻¹+R 2 x) x := by
    have B' : HasDerivAt (fun y : ℝ => -gamma-y⁻¹-D y) (-(-1/x^2)-(-R 2 x)) x := B
    convert B' using 1 <;> ring
  refine E.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx,IsOpen.mem_nhds isOpen_compl_singleton (show x ∈ ({0}:Set ℝ)ᶜ from hn)] with y hy hy0
  exact dg.series y hy hy0

lemma poly_series (dg : DigammaInput) (i : ℕ) (hi : 1 ≤ i) {x : ℝ} (hx : 0<x) :
    iteratedDeriv i psi x = coeff i * S (i+1) x := by
  induction i generalizing x with
  | zero => omega
  | succ i ih =>
    by_cases h : i=0
    · subst i
      simp only [Nat.zero_add,iteratedDeriv_one,coeff]
      rw [(psi_prime dg (by linarith : -1<x) hx.ne').deriv,S_split0 (by decide : 1<2) hx]
      norm_num
    · have hp : 1 < i+1 := by omega
      have H := (dS hp hx).const_mul (coeff i)
      have H' : HasDerivAt (iteratedDeriv i psi) (coeff i * (-(↑(i+1):ℝ)*S (i+2) x)) x := by
        apply H.congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact ih (by omega) hy
      rw [iteratedDeriv_succ,H'.deriv]
      simp only [coeff,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
      ring

def actualH (x : ℝ) : ℝ := if x=0 then 1+gamma-Real.pi^2/6 else (x^2-1)*deriv psi x - psi (x^2)

def actualG (i : ℕ) (x : ℝ) : ℝ := iteratedDeriv i psi (x+1)-x*iteratedDeriv (i+1) psi (Real.sqrt (x+1))

lemma actualH_eq (dg : DigammaInput) {x : ℝ} (hx : -1<x) : actualH x = h gamma x := by
  by_cases hn : x=0
  · subst x
    simp [actualH,h,D,dg.basel]; ring
  · have hh : 0<x^2 := by positivity
    rw [actualH,if_neg hn,(psi_prime dg hx hn).deriv,dg.series _ (by linarith) hh.ne']
    unfold h
    field_simp [hn] <;> ring

lemma coeff_succ (i : ℕ) : coeff (i+1) = -(i+1:ℕ)*(coeff i) := by
  simp [coeff,Nat.factorial_succ,pow_succ] <;> ring

lemma actualG_eq (dg : DigammaInput) (i : ℕ) (hi : 1 ≤ i) {x : ℝ} (hx : -1<x) :
    actualG i x = coeff i * G (i+1) (Real.sqrt (x+1)) := by
  have h : 0<x+1 := by linarith
  have hs : 0<Real.sqrt (x+1) := Real.sqrt_pos.2 h
  rw [actualG,poly_series dg i hi h,poly_series dg (i+1) (by omega) hs,G,Real.sq_sqrt h.le,coeff_succ]
  push_cast; ring

lemma coeff_odd {i : ℕ} (hi : Odd i) : coeff i = (i.factorial:ℝ) := by
  obtain ⟨k,hk⟩ := hi
  have E : i+1 = 2*(k+1) := by omega
  simp [coeff,E,pow_mul]

lemma coeff_even {i : ℕ} (hi : Even i) : coeff i = -(i.factorial:ℝ) := by
  obtain ⟨k,hk⟩ := hi
  have E : i+1 = 2*k+1 := by omega
  simp [coeff,E,pow_add,pow_mul]
end
end GuoQi
