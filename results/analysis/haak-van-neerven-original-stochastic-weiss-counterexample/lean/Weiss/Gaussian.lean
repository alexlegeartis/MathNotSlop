module

public import Weiss.Operators
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.HasLawExists
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Independent Gaussian series in a Hilbert space

The test is actual unconditional summability in Bochner L². The Hilbertian
square-sum equivalence below is proved here for arbitrary index sets.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped lp ENNReal InnerProductSpace

namespace Weiss

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {g : Ω → ℝ}

abbrev StdNormal (g : Ω → ℝ) (μ : Measure Ω) := HasLaw g (gaussianReal 0 1) μ

def normalLp (h : StdNormal g μ) : Lp ℝ 2 μ :=
  (h.memLp (IsGaussian.memLp_id _ _ (by norm_num))).toLp g

def times (h : StdNormal g μ) : E →L[ℝ] Lp E 2 μ :=
  (((ContinuousLinearMap.lsmul ℝ (E := E) ℝ).flip.compLpL₂ 2 μ).flip) (normalLp h)

lemma times_ae (h : StdNormal g μ) (x : E) :
    ⇑(times h x) =ᵐ[μ] fun ω => g ω • x := by
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ x).coeFn_compLp (normalLp h),
    (h.memLp (IsGaussian.memLp_id _ 2 (by norm_num))).coeFn_toLp] with ω hω hg
  exact hω.trans (congrArg (fun c : ℝ => c • x) hg)

lemma times_inner {f : Ω → ℝ} (h : StdNormal g μ) (k : StdNormal f μ) (x y : E) :
    inner ℝ (times h x) (times k y) = (∫ ω, g ω * f ω ∂μ) * inner ℝ x y := by
  rw [L2.inner_def, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [times_ae h x, times_ae k y] with ω hx hy
  rw [hx, hy, real_inner_smul_left, real_inner_smul_right, mul_assoc]

lemma normal_second (h : StdNormal g μ) : (∫ ω, g ω * g ω ∂μ) = 1 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral aemeasurable_id] at hv
  have he := h.integral_comp (f := fun x => x * x) (by fun_prop)
  simpa [integral_id_gaussianReal, sq] using he.trans (by
    simpa [integral_id_gaussianReal, sq] using hv : (∫ x, x * x ∂gaussianReal 0 1) = 1)

def timesIso (h : StdNormal g μ) : E →ₗᵢ[ℝ] Lp E 2 μ :=
  (times h).toLinearMap.isometryOfInner fun x y => by
    change inner ℝ (times h x) (times h y) = _
    rw [times_inner, normal_second h, one_mul]

lemma orthogonal_normals {X : ι → Ω → ℝ} (h : ∀ i, StdNormal (X i) μ)
    (ind : iIndepFun X μ) :
    OrthogonalFamily ℝ (fun _ : ι => E) (fun i => timesIso (h i)) := by
  intro i j hij x y
  change inner ℝ (times (h i) x) (times (h j) y) = 0
  rw [times_inner, (ind.indepFun hij).integral_fun_mul_eq_mul_integral
      (h i).aemeasurable.aestronglyMeasurable (h j).aemeasurable.aestronglyMeasurable,
    (h i).integral_eq, integral_id_gaussianReal, zero_mul, zero_mul]

lemma gaussian_series_iff [CompleteSpace E] {X : ι → Ω → ℝ}
    (h : ∀ i, StdNormal (X i) μ) (ind : iIndepFun X μ) (v : ι → E) :
    Summable (fun i => times (h i) (v i)) ↔ Summable (fun i => ‖v i‖ ^ 2) :=
  (orthogonal_normals (E := E) h ind).summable_iff_norm_sq_summable v

/-- Definition 2.1, allowing an arbitrary sequence of parameters. -/
def UniformGamma {J : Type} (T : J → H →L[ℝ] E) : Prop :=
  ∀ (u : HilbertBasis ℕ ℝ H) (z : ℕ → J) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (h : ∀ i, StdNormal (X i) μ), iIndepFun X μ →
    Summable (fun i => times (h i) (T (z i) (u i)))

end Weiss
