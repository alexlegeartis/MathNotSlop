import Base

noncomputable section
open Set Metric MeasureTheory
open scoped RealInnerProductSpace
namespace RZ
variable {n : ℕ}

-- Explicit standard analytic inputs on the concrete Euclidean sphere.
-- Source, normalization and dependencies are documented in CROSSWALK.md.
structure SurfaceData (n : ℕ) : Prop where
  finite : IsFiniteMeasure (sigma n)
  openPos : Measure.IsOpenPosMeasure (sigma n)
  moments : ∃ c : ℝ, 0 < c ∧ C (fun _ : S n => 1) = (fun _ => c) ∧
    ∀ ξ : S n, C (fun u => dot ξ u ^ 2 - 1 / (n : ℝ)) =
      (fun u => c / ((n : ℝ) + 1) * (dot ξ u ^ 2 - 1 / (n : ℝ)))

-- The denominator convention at zero is harmless: the stated support
-- separation ensures that the numerator is zero in a whole neighborhood.
def offKernel (ξ : S n) (f : F n) : F n := fun v => f v / |dot ξ v| ^ (n + 1)

def Away (ξ : S n) (f : F n) : Prop := ∃ η : ℝ, 0 < η ∧ ∀ v, |dot ξ v| < η → f v = 0

structure RubinOdd (n : ℕ) : Prop where
  -- Lemma 3.2 at parameters 2 and -n on the smooth even functions.
  onto : ∀ f : F n, ES f → ∃ g : F n, ES g ∧ C g = f
  maps : ∀ g : F n, ES g → ES (C g)
  -- Eq. (3.3) continued away from the equator and the same inversion.
  off_equator : ∀ ξ : S n, ∃ a : ℝ, a ≠ 0 ∧ ∀ (f g : F n),
    ES f → ES g → C g = f → Away ξ f → g ξ = a * (∫ v, offKernel ξ f v ∂sigma n)

-- Uniqueness of the symmetric generating measure/distribution. The definition
-- of Zonoid permits a measure not explicitly symmetric; averaging with its
-- antipodal image leaves the |dot| integral unchanged.
def DensityCriterion (n : ℕ) : Prop := ∀ g : F n, ES g → (Zonoid (C g) ↔ ∀ u, 0 ≤ g u)

-- Continuity of the kernel on the off-equator-supported functions.
theorem continuous_offKernel {ξ : S n} {f : F n} (hf : Continuous f) (ha : Away ξ f) :
    Continuous (offKernel ξ f) := by
  rcases ha with ⟨η, hη, hzero⟩
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : dot ξ x = 0
  · have hm : {z : S n | |dot ξ z| < η} ∈ nhds x :=
      (isOpen_Belt η ξ).mem_nhds (by simpa [Belt, hx] using hη)
    have he : offKernel ξ f =ᶠ[nhds x] (fun _ => 0) := by
      filter_upwards [hm] with z hz
      simp [offKernel, hzero z hz]
    exact continuousAt_const.congr he.symm
  · exact hf.continuousAt.div ((continuous_dot ξ).abs.pow _).continuousAt
      (pow_ne_zero _ (abs_ne_zero.mpr hx))

theorem offKernel_nonneg (ξ : S n) {f : F n} (hf : ∀ u, 0 ≤ f u) (v : S n) :
    0 ≤ offKernel ξ f v := div_nonneg (hf v) (pow_nonneg (abs_nonneg _) _)

theorem offKernel_pos_integral (sd : SurfaceData n) (ξ : S n) {f : F n}
    (hf : Continuous f) (ha : Away ξ f) (hnon : ∀ u, 0 ≤ f u)
    (hv : ∃ v, 0 < f v) : 0 < ∫ v, offKernel ξ f v ∂sigma n := by
  letI : IsFiniteMeasure (sigma n) := sd.finite
  letI : Measure.IsOpenPosMeasure (sigma n) := sd.openPos
  have hh := continuous_offKernel hf ha
  obtain ⟨v,hv⟩ := hv
  have hdot : dot ξ v ≠ 0 := by
    rcases ha with ⟨η,hη,hzero⟩
    intro he; have hz := hzero v (by simp [he,hη]); linarith
  refine integral_pos_of_integrable_nonneg_nonzero (x := v) hh ?_ (offKernel_nonneg ξ hnon) ?_
  · exact hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (div_pos hv (pow_pos (abs_pos.mpr hdot) _)).ne'

theorem C_integrable (sd : SurfaceData n) {g : F n} (hg : Continuous g) (u : S n) :
    Integrable (fun v => |dot u v| * g v) (sigma n) := by
  letI : IsFiniteMeasure (sigma n) := sd.finite
  exact ((continuous_dot u).abs.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem C_add (sd : SurfaceData n) {f g : F n} (hf : Continuous f) (hg : Continuous g) :
    C (fun x => f x + g x) = fun u => C f u + C g u := by
  funext u; unfold C
  simp only [mul_add]
  exact integral_add (C_integrable sd hf u) (C_integrable sd hg u)

theorem C_sub (sd : SurfaceData n) {f g : F n} (hf : Continuous f) (hg : Continuous g) :
    C (fun x => f x - g x) = fun u => C f u - C g u := by
  funext u; unfold C
  simp only [mul_sub]
  exact integral_sub (C_integrable sd hf u) (C_integrable sd hg u)

theorem C_mul (g : F n) (r : ℝ) :
    C (fun x => r * g x) = fun u => r * C g u := by
  funext u; unfold C
  rw [← integral_const_mul]
  congr 1; funext v; ring

theorem base_moment (sd : SurfaceData n) (hn : 0 < n) (ξ : S n) :
    ∃ c : ℝ, 0 < c ∧ C (fun _ : S n => 1) = (fun _ => c) ∧
      C (base ξ) = (fun u => c / ((n : ℝ) + 1) * ((n : ℝ) - dot ξ u ^ 2)) := by
  obtain ⟨c,hc,hconst,hquadratic⟩ := sd.moments
  refine ⟨c,hc,hconst,?_⟩
  have he : base ξ = (fun u => (1 - 1 / (n : ℝ)) * 1 - (dot ξ u ^ 2 - 1 / (n : ℝ))) := by
    funext u; unfold base; ring
  rw [he, C_sub sd, C_mul, hconst, hquadratic]
  · funext u; dsimp
    have H : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have H1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  · exact continuous_const.mul continuous_const
  · exact ((continuous_dot ξ).pow 2).sub continuous_const

end RZ
