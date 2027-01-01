import Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open MeasureTheory Set
open scoped ENNReal NNReal
namespace RV
noncomputable section

/-- N(m,v), parametrized by the variance, given by its ordinary density for
v>0 and the point mass for v=0. Only nonnegative variances are used. -/
def normal (m v:ℝ):Measure ℝ := if v=0 then Measure.dirac m else
  volume.withDensity (fun x=>ENNReal.ofReal
    (Real.exp (-(x-m)^2/(2*v))/Real.sqrt (2*Real.pi*v)))

/-- Explicit standard Gaussian integration facts. These are external
classical inputs in lieu of compiling mathlib's Gaussian distribution stack. -/
structure NormalFacts : Prop where
  prob : ∀ m v:ℝ, 0≤v → IsProbabilityMeasure (normal m v)
  add : ∀ m n v w:ℝ, 0≤v → 0≤w →
    ((normal m v).prod (normal n w)).map (fun p:ℝ×ℝ=>p.1+p.2)=normal (m+n) (v+w)
  mgf : ∀ m v t:ℝ, 0≤v →
    (∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂normal m v) =
      ENNReal.ofReal (Real.exp (t*m + t^2*v/2))

def nu (v t:ℝ):Measure ℝ := normal (-v*t/2) (v*t)
lemma nu_zero (v:ℝ) : nu v 0=Measure.dirac 0 := by simp [nu,normal]
lemma nu_zero_parameter (t:ℝ) : nu 0 t=Measure.dirac 0 := by simp [nu,normal]
lemma nu_prob (N:NormalFacts) {v t:ℝ} (hv:0≤v) (ht:0≤t) :
    IsProbabilityMeasure (nu v t) := N.prob _ _ (mul_nonneg hv ht)
lemma nu_add_parameter (N:NormalFacts) {v w t:ℝ} (hv:0≤v) (hw:0≤w) (ht:0≤t) :
    ((nu v t).prod (nu w t)).map (fun p:ℝ×ℝ=>p.1+p.2)=nu (v+w) t := by
  unfold nu
  rw [N.add _ _ _ _ (mul_nonneg hv ht) (mul_nonneg hw ht)]
  congr 1 <;> ring
lemma nu_add_time (N:NormalFacts) {v t u:ℝ} (hv:0≤v) (ht:0≤t) (hu:0≤u) :
    ((nu v t).prod (nu v u)).map (fun p:ℝ×ℝ=>p.1+p.2)=nu v (t+u) := by
  unfold nu
  rw [N.add _ _ _ _ (mul_nonneg hv ht) (mul_nonneg hv hu)]
  congr 1 <;> ring
lemma nu_normalized (N:NormalFacts) {v t:ℝ} (hv:0≤v) (ht:0≤t) :
    (∫⁻ x, ENNReal.ofReal (Real.exp x) ∂nu v t)=1 := by
  unfold nu
  have H:=N.mgf (-v*t/2) (v*t) 1 (mul_nonneg hv ht)
  have E : (-(v*t)/2+v*t/2:ℝ)=0 := by ring
  simpa [E] using H

def psi (v q:ℝ):ℝ := Real.log ((∫⁻ x, ENNReal.ofReal (Real.exp (q*x)) ∂nu v 1).toReal)
lemma psi_eq (N:NormalFacts) {v:ℝ} (hv:0≤v) (q:ℝ) :
    psi v q=v*(q^2-q)/2 := by
  rw [psi,nu,N.mgf _ _ _ (mul_nonneg hv zero_le_one),ENNReal.toReal_ofReal (Real.exp_pos _).le,Real.log_exp]
  ring
lemma nondegenerate (N:NormalFacts) {v:ℝ} (hv:0≤v) (hv1:v<1) : psi v 2<2 := by
  rw [psi_eq N hv]; linarith

def logt (l:ℝ):ℝ := Real.log l⁻¹
lemma logt_nonneg {l:ℝ} (hl:0<l) (hl1:l<1) : 0≤logt l := by
  exact (Real.log_pos ((one_lt_inv₀ hl).mpr hl1)).le

/-- The nonnegative finite scalar contributed by one coordinate. -/
def fac (l z:ℝ):ℝ≥0 := Real.toNNReal (l*Real.exp z)
lemma fac_meas (l:ℝ):Measurable (fac l) := by unfold fac; fun_prop
lemma fac_zero (l:ℝ):fac l 0=Real.toNNReal l := by simp [fac]
lemma fac_mul {l:ℝ} (hl:0<l) (z w:ℝ) :
    fac l z * fac l w=Real.toNNReal (l^2*Real.exp (z+w)) := by
  apply NNReal.eq
  simp only [NNReal.coe_mul,fac,Real.coe_toNNReal _ (mul_nonneg hl.le (Real.exp_pos _).le)]
  rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),Real.exp_add]
  ring

def fac2 (l z:ℝ):ℝ≥0 := Real.toNNReal (l^2*Real.exp z)
lemma fac2_meas (l:ℝ):Measurable (fac2 l) := by unfold fac2; fun_prop

end
end RV
