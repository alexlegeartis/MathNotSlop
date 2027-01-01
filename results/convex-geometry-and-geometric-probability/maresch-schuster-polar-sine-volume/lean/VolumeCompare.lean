import PolarIntegral
import Radial
open scoped BigOperators ENNReal RealInnerProductSpace
open MeasureTheory Set Finset
namespace MS
noncomputable section

/-- Volume of the polar of the sine-transform body with support function h. -/
def sinePolarVol {n} (μ : Measure (U n)) : ℝ := volume.real {y : E n | sineGauge μ y≤1}
def basisPolarVol {n} (b : OrthonormalBasis (Fin n) ℝ (E n)) : ℝ := volume.real {y : E n | basisGauge b y≤1}

section Polar
variable {n : ℕ} (C : PolarSeries n) {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (σ : Measure X) [IsProbabilityMeasure σ]
variable (f : X→ℝ) (hf : Continuous f) (lo : ∀ x,0≤f x) (hi : ∀ x,f x≤1)
include hf lo hi in
lemma power_int_bounds (k : ℕ) : 0≤(∫ x,f x^k ∂σ) ∧ (∫ x,f x^k ∂σ)≤1 := by
  constructor
  · exact integral_nonneg fun x=>pow_nonneg (lo x) _
  · have H : Integrable (fun x=>f x^k) σ := by
      apply Integrable.of_bound (C:=1) (hf.pow k).aestronglyMeasurable
      apply ae_of_all; intro x
      change ‖f x^k‖≤1
      rw [Real.norm_of_nonneg (pow_nonneg (lo x) _)]
      exact pow_le_one₀ (lo x) (hi x)
    simpa using integral_mono H (integrable_const (1:ℝ)) (fun x=>pow_le_one₀ (lo x) (hi x))
include hf lo hi in
lemma polar_summable : Summable (fun k=>C.c k*(∫ x,f x^k ∂σ)) :=
  Summable.of_nonneg_of_le (fun k=>mul_nonneg (C.pos k).le (power_int_bounds σ f hf lo hi k).1)
    (fun k=>mul_le_of_le_one_right (C.pos k).le (power_int_bounds σ f hf lo hi k).2) C.summable
end Polar

variable {n : ℕ} (hn : 2≤n) (D : AngularData n) (B : SqrtSeries) (C : PolarSeries n)
variable (cub : CubatureInput) (prior : SpanningInput)
variable (μ : Measure (U n)) [IsFiniteMeasure μ] (hi : IsoMeasure μ)
variable (b : OrthonormalBasis (Fin n) ℝ (E n))

include hn hi cub b in
lemma sine_volume_eq :
    sinePolarVol μ=D.κ*(∫ x,(1/((n:ℝ)-total B (AF μ) x))^n ∂D.σ) := by
  have H (x : U n) : 0<(n:ℝ)-total B (AF μ) x := by
    have h := total_le_one B (AF μ) (AF_zero μ) (AF_one μ hi) x
    have hn' : 2≤(n:ℝ) := by exact_mod_cast hn
    linarith
  have hp (x : U n) : 0<sineGauge μ (x:E n) := by rw [sine_sphere cub B μ hi x]; exact H x
  have he : (fun x : U n=>1/sineGauge μ (x:E n))=fun x=>(1/((n:ℝ)-total B (AF μ) x)) := by
    funext x; rw [sine_sphere cub B μ hi x]
  have hc : Continuous (fun x : U n=>1/((n:ℝ)-total B (AF μ) x)) :=
    continuous_const.div (continuous_const.sub (total_cont B _ (AF_zero μ) (AF_one μ hi) (AF_cont cub μ))) (fun x=>(H x).ne')
  unfold sinePolarVol
  rw [gauge_radial (axisUnit b ⟨0,by omega⟩) (sineGauge μ) hp (fun t ht x=>sine_hom μ t ht x),he]
  exact D.polar _ hc (fun x=>one_div_pos.mpr (H x))

include hn in
lemma basis_volume_eq :
    basisPolarVol b=D.κ*(∫ x,(1/((n:ℝ)-total B (BF b) x))^n ∂D.σ) := by
  have H (x : U n) : 0<(n:ℝ)-total B (BF b) x := by
    have h := total_le_one B (BF b) (BF_zero b) (BF_one b) x
    have hn' : 2≤(n:ℝ) := by exact_mod_cast hn
    linarith
  have hp (x : U n) : 0<basisGauge b (x:E n) := by rw [basis_sphere B b x]; exact H x
  have he : (fun x : U n=>1/basisGauge b (x:E n))=fun x=>(1/((n:ℝ)-total B (BF b) x)) := by
    funext x; rw [basis_sphere B b x]
  have hc : Continuous (fun x : U n=>1/((n:ℝ)-total B (BF b) x)) :=
    continuous_const.div (continuous_const.sub (total_cont B _ (BF_zero b) (BF_one b) (BF_cont b))) (fun x=>(H x).ne')
  unfold basisPolarVol
  rw [gauge_radial (axisUnit b ⟨0,by omega⟩) (basisGauge b) hp (fun t ht x=>basis_hom b t ht x),he]
  exact D.polar _ hc (fun x=>one_div_pos.mpr (H x))

include hn hi cub b in
lemma sine_volume_series :
    sinePolarVol μ=D.κ*(∑' k,C.c k*(∫ x,total B (AF μ) x^k ∂D.σ)) := by
  letI := D.prob
  rw [sine_volume_eq hn D B cub μ hi b]
  rw [integrate_polar D.σ C _ (total_cont B _ (AF_zero μ) (AF_one μ hi) (AF_cont cub μ)).measurable
    (total_nonneg B _ (AF_zero μ)) (total_le_one B _ (AF_zero μ) (AF_one μ hi))]

include hn in
lemma basis_volume_series :
    basisPolarVol b=D.κ*(∑' k,C.c k*(∫ x,total B (BF b) x^k ∂D.σ)) := by
  letI := D.prob
  rw [basis_volume_eq hn D B b]
  rw [integrate_polar D.σ C _ (total_cont B _ (BF_zero b) (BF_one b) (BF_cont b)).measurable
    (total_nonneg B _ (BF_zero b)) (total_le_one B _ (BF_zero b) (BF_one b))]

include hn hi cub prior D B C in
theorem polar_compare :
    sinePolarVol μ≤basisPolarVol b ∧ (sinePolarVol μ=basisPolarVol b ↔ IsCross μ) := by
  letI := D.prob
  have hcmp := deficit_cmp prior D cub B μ hi (by omega : 0<n) b
  have hF0 := total_nonneg B (AF μ) (AF_zero μ)
  have hF1 := total_le_one B (AF μ) (AF_zero μ) (AF_one μ hi)
  have hFc := total_cont B (AF μ) (AF_zero μ) (AF_one μ hi) (AF_cont cub μ)
  have hG0 := total_nonneg B (BF b) (BF_zero b)
  have hG1 := total_le_one B (BF b) (BF_zero b) (BF_one b)
  have hGc := total_cont B (BF b) (BF_zero b) (BF_one b) (BF_cont b)
  have hsF := polar_summable C D.σ _ hFc hF0 hF1
  have hsG := polar_summable C D.σ _ hGc hG0 hG1
  have H (k : ℕ) : C.c k*(∫ x,total B (AF μ) x^k ∂D.σ)≤C.c k*(∫ x,total B (BF b) x^k ∂D.σ) :=
    mul_le_mul_of_nonneg_left (hcmp k) (C.pos k).le
  have he1 := sine_volume_series hn D B C cub μ hi b
  have he2 := basis_volume_series hn D B C b
  constructor
  · rw [he1,he2]
    exact mul_le_mul_of_nonneg_left (hsF.tsum_le_tsum H hsG) D.κpos.le
  · constructor
    · intro he
      by_contra hc
      have hb := mul_lt_mul_of_pos_left (deficit_strict prior D cub B μ hi (by omega) b hc) (C.pos 2)
      have hs := Summable.tsum_lt_tsum_of_nonneg
        (fun k=>mul_nonneg (C.pos k).le (power_int_bounds D.σ _ hFc hF0 hF1 k).1) H hb hsG
      have hh := mul_lt_mul_of_pos_left hs D.κpos
      rw [←he1,←he2] at hh
      exact hh.ne he
    · intro hc
      rw [he1,he2]
      simp_rw [deficit_eq_cross prior D B μ hi (by omega : 0<n) b hc]
end
end MS
