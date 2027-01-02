import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Set Metric MeasureTheory Real
open scoped ENNReal InnerProductSpace
noncomputable section
namespace NP
abbrev V := EuclideanSpace ℝ (Fin 3)
noncomputable instance : MeasurableSpace V := borel V
instance : BorelSpace V := ⟨rfl⟩
def xyz (a b c : ℝ) : V := WithLp.toLp 2 ![a,b,c]
@[simp] theorem xyz0 (a b c : ℝ) : xyz a b c 0 = a := rfl
@[simp] theorem xyz1 (a b c : ℝ) : xyz a b c 1 = b := rfl
@[simp] theorem xyz2 (a b c : ℝ) : xyz a b c 2 = c := rfl
def e (i : Fin 3) : V := PiLp.single 2 i 1
def north : V := xyz 0 0 1
def south : V := xyz 0 0 (-1)
def reflect (x : V) : V := xyz (x 0) (x 1) (-x 2)
theorem ext3 {x y : V} (a : x 0 = y 0) (b : x 1 = y 1) (c : x 2 = y 2) : x = y := by
  ext i
  fin_cases i <;> assumption
theorem norm_sq (x : V) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
theorem norm_xyz (a b c : ℝ) : ‖xyz a b c‖ = Real.sqrt (a^2+b^2+c^2) := by
  have h := norm_sq (xyz a b c)
  simp only [xyz0,xyz1,xyz2] at h
  rw [← h, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
@[simp] theorem norm_north : ‖north‖ = 1 := by rw [north, norm_xyz]; norm_num
@[simp] theorem norm_south : ‖south‖ = 1 := by rw [south, norm_xyz]; norm_num
@[simp] theorem reflect_north : reflect north = south := by rfl
@[simp] theorem reflect_south : reflect south = north := by
  apply ext3 <;> simp [reflect,north,south]
@[simp] theorem reflect_reflect (x : V) : reflect (reflect x) = x := by
  apply ext3 <;> simp [reflect]
@[simp] theorem norm_reflect (x : V) : ‖reflect x‖ = ‖x‖ := by
  rw [reflect,norm_xyz,neg_sq,←norm_sq,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
theorem north_ne_south : north ≠ south := by
  intro h; have h' := congrArg (fun x : V => x 2) h; norm_num [north,south] at h'
@[simp] theorem north_ne_zero : north ≠ 0 := by
  intro h; simpa using congrArg norm h
@[simp] theorem south_ne_zero : south ≠ 0 := by
  intro h; simpa using congrArg norm h
/-- A compact convex body with nonempty interior and a smooth strictly
    positive curvature boundary. Locally it has a strongly convex smooth
    defining function with nonzero derivative. -/
def GoodBody (K : Set V) : Prop :=
  IsCompact K ∧ (interior K).Nonempty ∧ StrictConvex ℝ K ∧
  ∀ x ∈ frontier K, ∃ U : Set V, IsOpen U ∧ x ∈ U ∧
    ∃ F : V → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) F U ∧ F x = 0 ∧ fderiv ℝ F x ≠ 0 ∧
      (∃ m : ℝ, 0 < m ∧ StrongConvexOn U m F) ∧
      K ∩ U = {y | y ∈ U ∧ F y ≤ 0}
/-- Mathlib's diameter-normalized 2-dimensional Hausdorff measure is
    multiplied by π/4 to obtain the usual Euclidean surface area. -/
def area (K : Set V) : Measure V :=
  (ENNReal.ofReal (Real.pi / 4)) • (Measure.hausdorffMeasure 2 : Measure V).restrict (frontier K)
def potential (K : Set V) (f : V → ℝ) (y : V) : ℝ :=
  ∫ x, f x * (dist y x)⁻¹ ∂area K
def Fsurf (K : Set V) : ℝ := potential K (fun _ => 1) 0

def grad (f : V → ℝ) (x : V) : V :=
  WithLp.toLp 2 (fun i => fderiv ℝ f x (e i))
def divergence (N : V → V) (x : V) : ℝ :=
  ∑ i, (fderiv ℝ N x (e i)) i
/-- The classical coordinate Laplacian, written using derivatives of restrictions to axes. -/
def Lap (f : V → ℝ) (x : V) : ℝ :=
  ∑ i, deriv (fun (s : ℝ) => deriv (fun (t : ℝ) => f (x + t • e i)) s) (0 : ℝ)
def OutNormal (K : Set V) (N : V → V) : Prop :=
  ∀ x ∈ frontier K, ‖N x‖ = 1 ∧ ∀ y ∈ K, ⟪N x, y-x⟫_ℝ ≤ 0
def NormalData (K : Set V) (N : V → V) : Prop :=
  OutNormal K N ∧ ∃ U : Set V, IsOpen U ∧ frontier K ⊆ U ∧
     ContDiffOn ℝ (⊤ : ℕ∞) N U ∧ ∀ x ∈ U, ‖N x‖ = 1

/-- Literal problem 149, strengthened to unique contact and smooth positive curvature. -/
def Q149 : Prop :=
  ∃ K L : Set V, GoodBody K ∧ GoodBody L ∧ K ⊆ L ∧
     frontier K ∩ frontier L = {0} ∧ Fsurf L < Fsurf K
/-- Literal problem 150, with a pair of distinct reflected boundary points. -/
def Q150 : Prop :=
  ∃ K : Set V, GoodBody K ∧ ∃ f : V → ℝ, ContinuousOn f (frontier K) ∧
    (∀ x ∈ frontier K, 0 < f x) ∧
    (∃ r > 0, ∀ y : V, r < ‖y‖ → potential K f (reflect y) = potential K f y) ∧
    reflect '' frontier K ≠ frontier K ∧
    (∃ x ∈ frontier K, reflect x ∈ frontier K ∧ reflect x ≠ x ∧ f (reflect x) ≠ f x)
end NP
