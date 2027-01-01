import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace HardyPower
open Filter Topology MeasureTheory Set Real
open scoped ENNReal BigOperators
noncomputable section

def phase (ξ x:ℝ) : ℂ := Complex.exp (((ξ*x:ℝ):ℂ)*Complex.I)
lemma phase_cont (ξ:ℝ) : Continuous (phase ξ) := by unfold phase; fun_prop
lemma phase_cont_freq (x:ℝ) : Continuous (fun ξ=>phase ξ x) := by unfold phase; fun_prop
lemma phase_norm (ξ x:ℝ) : ‖phase ξ x‖=1 := by
  rw [phase,Complex.norm_exp,Complex.mul_re]
  simp
lemma phase_zero (x:ℝ) : phase 0 x=1 := by simp [phase]
lemma phase_add (ξ η x:ℝ) : phase (ξ+η) x=phase ξ x*phase η x := by
  unfold phase
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring
lemma phase_neg (ξ x:ℝ) : star (phase ξ x)=phase (-ξ) x := by
  unfold phase
  change (starRingEnd ℂ) (Complex.exp (((ξ*x:ℝ):ℂ)*Complex.I)) = _
  rw [←Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,neg_mul,Complex.ofReal_neg,mul_neg,neg_mul]
lemma phase_mul_arg (ξ x:ℝ) : phase ξ (-x)=phase (-ξ) x := by
  unfold phase
  congr 1
  ring

/-- Normalized circle integration in the fundamental interval (0,2π].
The endpoints have measure zero, so this is also the [0,2π) convention. -/
def μcircle : Measure ℝ := ENNReal.ofReal ((2*π)⁻¹) • volume.restrict (Ioc 0 (2*π))
def FT (μ:Measure ℝ) (f:ℝ→ℂ) (ξ:ℝ) : ℂ := ∫ x, f x*phase (-ξ) x ∂μ
def L1norm (μ:Measure ℝ) (f:ℝ→ℂ) : ℝ := ∫ x, ‖f x‖ ∂μ
def Hcircle (f:ℝ→ℂ) : Prop := Integrable f μcircle ∧ ∀ n:ℤ, n<0 → FT μcircle f n=0
def Hline (f:ℝ→ℂ) : Prop := Integrable f volume ∧ ∀ ξ:ℝ, ξ<0 → FT volume f ξ=0

lemma phase_mul_int {μ:Measure ℝ} {f:ℝ→ℂ} (hf:Integrable f μ) (ξ:ℝ) :
    Integrable (fun x=>f x*phase ξ x) μ := by
  apply hf.norm.mono'
  · exact hf.aestronglyMeasurable.mul (phase_cont ξ).aestronglyMeasurable
  · exact Eventually.of_forall fun x=>by rw [norm_mul,phase_norm,mul_one]

lemma FT_bound {μ:Measure ℝ} {f:ℝ→ℂ} (hf:Integrable f μ) (ξ:ℝ) :
    ‖FT μ f ξ‖≤L1norm μ f := by
  calc
    _ ≤ ∫ x, ‖f x*phase (-ξ) x‖ ∂μ := norm_integral_le_integral_norm _
    _ = _ := by unfold L1norm; simp_rw [norm_mul,phase_norm,mul_one]
lemma L1norm_nonneg (μ:Measure ℝ) (f:ℝ→ℂ) : 0≤L1norm μ f := by
  exact integral_nonneg (fun _=>norm_nonneg _)
lemma FT_smul (μ:Measure ℝ) (a:ℂ) (f:ℝ→ℂ) (ξ:ℝ) : FT μ (fun x=>a*f x) ξ=a*FT μ f ξ := by
  unfold FT
  simp_rw [mul_assoc]
  exact integral_const_mul _ _

def cTerm (a:ℝ) (f:ℝ→ℂ) (n:ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖FT μcircle f ((n+1:ℕ):ℝ)‖^a/((n+1:ℕ):ℝ))
def cPower (a:ℝ) (f:ℝ→ℂ) : ℝ≥0∞ := ∑' n:ℕ,cTerm a f n
def lTerm (a:ℝ) (f:ℝ→ℂ) (ξ:ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖FT volume f ξ‖^a/ξ)
def lPower (a:ℝ) (f:ℝ→ℂ) : ℝ≥0∞ := ∫⁻ ξ in Ioi 0,lTerm a f ξ ∂volume

/-- The order-one Hardy inequality on the circle, source Sababheh (2008)
Eq.(1.1) and Remark 1. Extended values encode convergence rather than Lean's
default value of a nonsummable real series. -/
def CircleHardyInput : Prop := ∃ C:ℝ, 0<C ∧ ∀ f, Hcircle f →
    cPower 1 f≤ENNReal.ofReal (C*L1norm μcircle f)
/-- The order-one Hardy inequality on the analytic line, Sababheh (2009)
Theorem 3.1 p3, under the exact Fourier convention above. -/
def LineHardyInput : Prop := ∃ C:ℝ, 0<C ∧ ∀ f, Hline f →
    lPower 1 f≤ENNReal.ofReal (C*L1norm volume f)

def CircleBound (a:ℝ) : Prop := ∃ C:ℝ, 0<C ∧ ∀ f, Hcircle f →
    cPower a f≤ENNReal.ofReal (C*(L1norm μcircle f)^a)
def LineBound (a:ℝ) : Prop := ∃ C:ℝ, 0<C ∧ ∀ f, Hline f →
    lPower a f≤ENNReal.ofReal (C*(L1norm volume f)^a)
end
end HardyPower
