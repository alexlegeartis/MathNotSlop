import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open MeasureTheory Set Filter Matrix
open scoped BigOperators ENNReal NNReal Topology
namespace Haddad
abbrev V (n : ℕ) := Fin n → ℝ
variable {n : ℕ}
def radius (x : V n) : ℝ := Real.sqrt (∑ i, (x i)^2)
lemma radius_nonneg (x : V n) : 0 ≤ radius x := Real.sqrt_nonneg _
lemma radius_sq (x : V n) : radius x ^ 2 = ∑ i, (x i)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
lemma radius_eq_zero {x : V n} : radius x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hsum : ∑ j, (x j)^2 = 0 := by rw [← radius_sq, h]; norm_num
    have hl := Finset.single_le_sum (f := fun j => (x j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hsum] at hl
    have : x i = 0 := by nlinarith [sq_nonneg (x i)]
    exact this
  · rintro rfl; simp [radius]
lemma radius_pos {x : V n} (hx : x ≠ 0) : 0 < radius x :=
  lt_of_le_of_ne (radius_nonneg x) (Ne.symm (mt radius_eq_zero.mp hx))
lemma radius_smul (a : ℝ) (x : V n) : radius (a • x) = |a| * radius x := by
  unfold radius
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
lemma radius_coord (x : V n) (i : Fin n) : |x i| ≤ radius x := by
  have h := Finset.single_le_sum (f := fun j => (x j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← radius_sq] at h
  have h2 := sq_abs (x i)
  have hp := radius_nonneg x
  have h3 := abs_nonneg (x i)
  nlinarith
lemma continuous_radius : Continuous (radius : V n → ℝ) := by unfold radius; fun_prop

def direction (x : V n) : V n := (radius x)⁻¹ • x
lemma measurable_direction : Measurable (direction : V n → V n) := by
  unfold direction
  exact continuous_radius.measurable.inv.smul measurable_id
lemma direction_radius {x : V n} (hx : x ≠ 0) : radius (direction x) = 1 := by
  rw [direction, radius_smul, abs_of_nonneg (inv_nonneg.mpr (radius_nonneg x)), inv_mul_cancel₀ (radius_pos hx).ne']
lemma direction_recover (x : V n) : radius x • direction x = x := by
  by_cases hx : x = 0
  · simp [hx, direction]
  · rw [direction, smul_smul, mul_inv_cancel₀ (radius_pos hx).ne', one_smul]

def cols (v : Fin n → V n) : Matrix (Fin n) (Fin n) ℝ := fun i j => v j i
def detAbs (v : Fin n → V n) : ℝ := |(cols v).det|
lemma detAbs_nonneg (v : Fin n → V n) : 0 ≤ detAbs v := abs_nonneg _
lemma continuous_detAbs : Continuous (detAbs : (Fin n → V n) → ℝ) := by
  change Continuous (fun v : Fin n → V n => |(cols v).det|)
  simp_rw [Matrix.det_apply', cols]
  fun_prop
lemma detAbs_scale (r : Fin n → ℝ) (v : Fin n → V n) :
    detAbs (fun j => r j • v j) = (∏ j, |r j|) * detAbs v := by
  unfold detAbs
  have h : cols (fun j => r j • v j) = Matrix.of (fun i j => r j * (cols v) i j) := rfl
  rw [h, Matrix.det_mul_row, abs_mul, Finset.abs_prod]
lemma detAbs_trans (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → V n) :
    detAbs (fun j => A *ᵥ v j) = |A.det| * detAbs v := by
  unfold detAbs
  have h : cols (fun j => A *ᵥ v j) = A * cols v := by ext i j; rfl
  rw [h, Matrix.det_mul, abs_mul]

lemma continuous_dot (x : V n) : Continuous (fun u : V n => dotProduct x u) := by
  unfold dotProduct; fun_prop
lemma dot_direction (x u : V n) : radius u * dotProduct x (direction u) = dotProduct x u := by
  conv_rhs => rw [← direction_recover u]
  rw [dotProduct_smul]
  rfl

def Q (μ : Measure (V n)) (p : ℝ) (x : V n) : ℝ := ∫ u, |dotProduct x u| ^ p ∂μ
def D (μ : Measure (V n)) (p : ℝ) : ℝ :=
  ∫ v : Fin n → V n, detAbs v ^ p ∂(Measure.pi (fun _ => μ))
def K (μ : Measure (V n)) (p : ℝ) : Set (V n) := {x | Q μ p x ≤ 1}
def KV (μ : Measure (V n)) (p : ℝ) : ℝ := (volume (K μ p)).toReal
lemma Q_nonneg (μ : Measure (V n)) (p : ℝ) (x : V n) : 0 ≤ Q μ p x :=
  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
lemma D_nonneg (μ : Measure (V n)) (p : ℝ) : 0 ≤ D μ p :=
  integral_nonneg fun _ => Real.rpow_nonneg (detAbs_nonneg _) _
lemma KV_nonneg (μ : Measure (V n)) (p : ℝ) : 0 ≤ KV μ p := ENNReal.toReal_nonneg

def UnitMeasure (μ : Measure (V n)) : Prop := ∀ᵐ u ∂μ, radius u = 1
def Isotropic (μ : Measure (V n)) : Prop := ∀ i j : Fin n,
    (∫ u, u i * u j ∂μ) = if i = j then 1 else 0

def volp (n : ℕ) (p : ℝ) : ℝ := 2^n * Real.Gamma (1+1/p)^n / Real.Gamma (1+(n:ℝ)/p)
def kappa (n : ℕ) : ℝ := volp n 2
lemma volp_pos (n : ℕ) {p : ℝ} (hp : 0 < p) : 0 < volp n p := by
  unfold volp
  apply div_pos
  · apply mul_pos (by positivity)
    apply pow_pos
    exact Real.Gamma_pos_of_pos (by positivity)
  · exact Real.Gamma_pos_of_pos (by positivity)

end Haddad
