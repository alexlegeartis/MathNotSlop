import Normalize
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set Real ENNReal Filter
open scoped BigOperators
noncomputable section
namespace BlockSums

/-- Heat parameter t corresponds to covariance 2t I. -/
def k (t x : ℝ) : ℝ := (Real.sqrt (4*Real.pi*t))⁻¹ * Real.exp (-(1/(4*t))*x^2)
def heat (n : ℕ) (t : ℝ) (x : V n) : ℝ := ∏ i,k t (x i)

theorem k_pos {t : ℝ} (ht : 0<t) (x : ℝ) : 0<k t x := by
  unfold k
  positivity

theorem k_cont (t : ℝ) : Continuous (k t) := by unfold k; fun_prop

theorem k_integrable {t : ℝ} (ht : 0<t) : Integrable (k t) := by
  unfold k
  exact ((integrable_exp_neg_mul_sq_iff.mpr (by positivity : 0<1/(4*t)))).const_mul _

theorem k_mass {t : ℝ} (ht : 0<t) : (∫ x, k t x)=1 := by
  unfold k
  rw [integral_const_mul,integral_gaussian]
  have H : Real.pi/(1/(4*t))=4*Real.pi*t := by field_simp
  rw [H]
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))

theorem heat_pos (n : ℕ) {t : ℝ} (ht : 0<t) (x : V n) : 0<heat n t x :=
  Finset.prod_pos (fun i _ => k_pos ht (x i))

theorem heat_cont (n : ℕ) (t : ℝ) : Continuous (heat n t) := by
  unfold heat
  exact continuous_finsetProd _ (fun i _ => (k_cont t).comp (continuous_apply i))

theorem heat_integrable (n : ℕ) {t : ℝ} (ht : 0<t) : Integrable (heat n t) := by
  exact Integrable.fintype_prod (f:=fun _ : Fin n=>k t)
    (μ:=fun _=>volume) (fun _=>k_integrable ht)

theorem heat_integral (n : ℕ) {t : ℝ} (ht : 0<t) : (∫ x, heat n t x)=1 := by
  unfold heat
  rw [integral_fintype_prod_volume_eq_pow,k_mass ht,one_pow]

theorem heat_density (n : ℕ) {t : ℝ} (ht : 0<t) : IsDensity (heat n t) := by
  refine ⟨(heat_cont n t).measurable,fun x=>(heat_pos n ht x).le,?_⟩
  rw [density,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (heat_integrable n ht)
      (Eventually.of_forall fun x=>(heat_pos n ht x).le),
    heat_integral n ht,ENNReal.ofReal_one]

def sqsum {n : ℕ} (x : V n) : ℝ := ∑ i,x i^2

theorem heat_formula (n : ℕ) (t : ℝ) (x : V n) :
    heat n t x = ((Real.sqrt (4*Real.pi*t))⁻¹)^n * Real.exp (-(1/(4*t))*sqsum x) := by
  unfold heat k sqsum
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ←Real.exp_sum,Finset.mul_sum]

theorem heat_bound (n : ℕ) {t : ℝ} (ht : 0<t) (x : V n) :
    |heat n t x|≤((Real.sqrt (4*Real.pi*t))⁻¹)^n := by
  rw [abs_of_pos (heat_pos n ht x),heat_formula]
  have hs : 0≤sqsum x := Finset.sum_nonneg fun i _=>sq_nonneg (x i)
  have he : Real.exp (-(1/(4*t))*sqsum x)≤1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hs)
  conv_rhs => rw [← mul_one (((Real.sqrt (4*Real.pi*t))⁻¹)^n)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

/-- Karamata, applied to the strictly convex square function
(Marshall–Olkin–Arnold, 2011, Ch. 3 C.1, p.92). -/
def SquareMajorization : Prop :=
  ∀ (n : ℕ) (x y : V n), Majorizes x y → sqsum y≤sqsum x

theorem heat_schur (H : SquareMajorization) (n : ℕ) {t : ℝ} (ht : 0<t) :
    SchurConcave (heat n t) := by
  intro x y h
  have H' := H n x y h
  rw [heat_formula,heat_formula]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left H' (neg_nonpos.mpr (by positivity))

theorem heat2_formula {t : ℝ} (ht : 0<t) (x : V 2) :
    heat 2 t x = (4*Real.pi*t)⁻¹ * Real.exp (-(1/(4*t))*sqsum x) := by
  rw [heat_formula,inv_pow,Real.sq_sqrt (by positivity)]

theorem heat4_formula {t : ℝ} (ht : 0<t) (x : V 4) :
    heat 4 t x = ((4*Real.pi*t)⁻¹)^2 * Real.exp (-(1/(4*t))*sqsum x) := by
  rw [heat_formula]
  have H : ((Real.sqrt (4*Real.pi*t))⁻¹)^4 = ((4*Real.pi*t)⁻¹)^2 := by
    calc
      ((Real.sqrt (4*Real.pi*t))⁻¹)^4 =
        (((Real.sqrt (4*Real.pi*t))⁻¹)^2)^2 := by ring
      _ = ((4*Real.pi*t)⁻¹)^2 := by rw [inv_pow,Real.sq_sqrt (by positivity)]
  rw [H]

theorem coord_sqsum (y u : V 2) :
    sqsum (coord y u) = sqsum y/2+2*sqsum u := by
  simp [sqsum,Fin.sum_univ_four,Fin.sum_univ_two,coord]
  ring

/-- The covariance doubling is verified from the actual determinant-one
coordinate formula, not an assumed Gaussian block-sum theorem. -/
theorem heat_factor {t : ℝ} (ht : 0<t) (y u : V 2) :
    heat 4 t (coord y u)=heat 2 (2*t) y*heat 2 (t/2) u := by
  rw [heat4_formula ht,heat2_formula (by positivity : 0<2*t),heat2_formula (by positivity : 0<t/2),coord_sqsum]
  have hC : ((4*Real.pi*t)⁻¹)^2 =
      (4*Real.pi*(2*t))⁻¹*(4*Real.pi*(t/2))⁻¹ := by
    field_simp [Real.pi_ne_zero,ht.ne']
  have hE : -(1/(4*t))*(sqsum y/2+2*sqsum u) =
      -(1/(4*(2*t)))*sqsum y+ -(1/(4*(t/2)))*sqsum u := by
    field_simp [ht.ne']; ring
  rw [hC,hE,Real.exp_add]
  ring

theorem heat_block {t : ℝ} (ht : 0<t) :
    Measure.map block (density (heat 4 t)) = density (heat 2 (2*t)) := by
  apply pair_sum_density_of_fibers (heat_cont 4 t).measurable
  intro y
  simp_rw [heat_factor ht y,ENNReal.ofReal_mul (heat_pos 2 (by positivity : 0<2*t) y).le]
  rw [lintegral_const_mul (f:=fun u=>ENNReal.ofReal (heat 2 (t/2) u)) _ (ENNReal.measurable_ofReal.comp (heat_cont 2 (t/2)).measurable)]
  have H := (heat_density 2 (by positivity : 0<t/2)).2.2
  rw [density,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at H
  rw [H,mul_one]

end BlockSums
