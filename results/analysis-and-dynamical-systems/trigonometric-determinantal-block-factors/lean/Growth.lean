module
public import ExpPoly
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Tactic.Linarith

@[expose] public section
open scoped BigOperators Topology
open Polynomial Finset Filter
namespace TDBF
noncomputable def polyBudget (P : ℂ[X]) : ℝ :=
  ∑ j∈range (P.natDegree+1),‖P.coeff j‖

theorem polyBudget_nonneg (P : ℂ[X]) : 0≤polyBudget P := Finset.sum_nonneg fun _ _=>norm_nonneg _

theorem poly_bound (P : ℂ[X]) (D n : ℕ) (hD : P.natDegree≤D) :
    ‖P.eval (n:ℂ)‖≤polyBudget P*(n+1:ℝ)^D := by
  rw [Polynomial.eval_eq_sum_range,polyBudget,sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_mul,norm_pow,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hj' := mem_range.mp hj
  calc (n:ℝ)^j ≤ (n+1:ℝ)^j := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ _ := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by omega)

theorem run_bound (k t : ℕ) (ht : k=0 ∨ k∣t) :
    ∃ C : ℝ, 0≤C ∧ ∃ D : ℕ, ∀ n : ℕ,
      ‖run k (t*n)‖≤C*(n+1:ℝ)^D*‖base k t‖^n := by
  classical
  let C := ∑ e∈freqSet k,polyBudget (runPoly k t e)
  let D := (freqSet k).sup (fun e=>(runPoly k t e).natDegree)
  refine ⟨C,Finset.sum_nonneg fun _ _=>polyBudget_nonneg _,D,?_⟩
  intro n
  rw [run_exponential_polynomial k t n ht]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,norm_pow,α_norm]
  unfold C
  rw [sum_mul,sum_mul]
  apply Finset.sum_le_sum
  intro e he
  exact mul_le_mul_of_nonneg_right
    (poly_bound _ _ _ (Finset.le_sup (f:=fun e=>(runPoly k t e).natDegree) he)) (by positivity)

section Spectrum
variable {E : Type*} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] [NormOneClass E]

/-- A polynomial times r^n bound for powers after a fixed shift of two
precludes a spectral point of modulus larger than r. -/
theorem spectrum_le_of_shifted_bound (T : E) (r C : ℝ) (hr : 0<r) (hC : 0≤C)
    (D : ℕ) (h : ∀ n : ℕ, ‖T^(n+2)‖≤C*(n+1:ℝ)^D*r^n)
    {z : ℂ} (hz : z∈spectrum ℂ T) : ‖z‖≤r := by
  by_contra! hnr
  have hnz : 0<‖z‖ := hr.trans hnr
  let q := r/‖z‖
  have hq0 : 0≤q := div_nonneg hr.le hnz.le
  have hq1 : q<1 := (div_lt_one hnz).mpr hnr
  have hb (n : ℕ) : ‖z‖^2≤C*(n+1:ℝ)^D*q^n := by
    have hh := spectrum.norm_le_norm_of_mem (spectrum.pow_mem_pow T (n+2) hz)
    rw [norm_pow,pow_add] at hh
    have hz := hh.trans (h n)
    have hpos : 0<‖z‖^n := pow_pos hnz _
    dsimp [q]
    rw [div_pow,←mul_div_assoc,le_div_iff₀ hpos]
    rwa [mul_comm (‖z‖^2)]
  have hlim0 : Tendsto (fun n : ℕ=>(n:ℝ)^D*q^n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one D hq0 hq1
  have hlim : Tendsto (fun n : ℕ=>C*2^D*((n:ℝ)^D*q^n)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hlim0
  have he : ∀ᶠ n : ℕ in atTop, ‖z‖^2≤C*2^D*((n:ℝ)^D*q^n) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    obtain hbn := hb n
    have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
    have hpow : (n+1:ℝ)^D≤(2*(n:ℝ))^D := pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ C*(n+1:ℝ)^D*q^n := hbn
      _ ≤ C*(2*(n:ℝ))^D*q^n := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) (pow_nonneg hq0 _)
      _ = _ := by rw [mul_pow]; ring
  have hcontra := le_of_tendsto_of_tendsto tendsto_const_nhds hlim he
  nlinarith
end Spectrum

#print axioms TDBF.run_bound
#print axioms TDBF.spectrum_le_of_shifted_bound
end TDBF
