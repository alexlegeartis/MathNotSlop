import Base

noncomputable section
open MeasureTheory Set Filter Matrix
open scoped BigOperators ENNReal NNReal Topology
namespace Haddad
variable {X : Type*} [MeasurableSpace X] {n : ℕ}

def weight (g : X → V n) (p : ℝ) (x : X) : ℝ := radius (g x) ^ p
lemma weight_nonneg (g : X → V n) (p : ℝ) (x : X) : 0 ≤ weight g p x :=
  Real.rpow_nonneg (radius_nonneg _) _
lemma weight_measurable {g : X → V n} (hg : Measurable g) {p : ℝ} (hp : 0 ≤ p) : Measurable (weight g p) := by
  exact (Real.continuous_rpow_const hp).measurable.comp (continuous_radius.measurable.comp hg)

def den (μ : Measure X) (w : X → ℝ) := μ.withDensity (fun x => ENNReal.ofReal (w x))
lemma den_finite (μ : Measure X) (w : X → ℝ) (hw : Integrable w μ) (h0 : ∀ x, 0 ≤ w x) :
    IsFiniteMeasure (den μ w) := by
  constructor
  rw [den, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hw (Filter.Eventually.of_forall h0)]
  exact ENNReal.ofReal_lt_top

lemma den_integral (μ : Measure X) (w : X → ℝ) (hm : Measurable w) (h0 : ∀ x, 0 ≤ w x)
    (f : X → ℝ) : (∫ x, f x ∂den μ w) = ∫ x, w x * f x ∂μ := by
  unfold den
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext x; simp [ENNReal.toReal_ofReal (h0 x)]

-- Rectangular uniqueness and Fubini give the product density without assuming it.
lemma den_pi (μ : Measure X) [SigmaFinite μ] (w : X → ℝ)
    (hw : Integrable w μ) (h0 : ∀ x, 0 ≤ w x) :
    Measure.pi (fun _ : Fin n => den μ w) =
      den (Measure.pi (fun _ : Fin n => μ)) (fun v => ∏ i, w (v i)) := by
  haveI := den_finite μ w hw h0
  apply Measure.pi_eq
  intro s hs
  change (Measure.pi (fun _ : Fin n => μ)).withDensity
    (fun v => ENNReal.ofReal (∏ i, w (v i))) (Set.univ.pi s) =
    ∏ i, μ.withDensity (fun x => ENNReal.ofReal (w x)) (s i)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  simp_rw [withDensity_apply _ (hs _)]
  have hi : ∀ i : Fin n, Integrable w (μ.restrict (s i)) := fun i => hw.mono_measure Measure.restrict_le_self
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
       (Filter.Eventually.of_forall fun v => Finset.prod_nonneg fun i _ => h0 (v i)),
       integral_fintype_prod_eq_prod]
  simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (Filter.Eventually.of_forall h0)]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg h0]

-- Weighted direction image, left unsymmetrized. All the quantities use even functions of each column.
def rep (μ : Measure X) (g : X → V n) (p : ℝ) : Measure (V n) :=
  Measure.map (direction ∘ g) (den μ (weight g p))
lemma rep_finite (μ : Measure X) (g : X → V n) (p : ℝ)
    (hw : Integrable (weight g p) μ) : IsFiniteMeasure (rep μ g p) := by
  haveI := den_finite μ (weight g p) hw (weight_nonneg g p)
  unfold rep; infer_instance
lemma rep_unit (μ : Measure X) (g : X → V n) (p : ℝ) (hg : Measurable g) (hp : 0 < p) :
    UnitMeasure (rep μ g p) := by
  unfold UnitMeasure rep
  rw [ae_map_iff (measurable_direction.comp hg).aemeasurable (measurableSet_eq_fun continuous_radius.measurable measurable_const)]
  unfold den
  rw [ae_withDensity_iff ((weight_measurable hg hp.le).ennreal_ofReal)]
  filter_upwards with x hx
  change radius (direction (g x)) = 1
  apply direction_radius
  intro h; apply hx
  simp [weight, h, radius, Real.zero_rpow hp.ne']

def GQ (μ : Measure X) (g : X → V n) (p : ℝ) (x : V n) : ℝ :=
  ∫ u, |dotProduct x (g u)| ^ p ∂μ
def GD (μ : Measure X) (g : X → V n) (p : ℝ) : ℝ :=
  ∫ v : Fin n → X, detAbs (fun j => g (v j)) ^ p ∂(Measure.pi (fun _ => μ))
lemma dot_factor (p : ℝ) (x y : V n) :
    |dotProduct x y| ^ p = (radius y) ^ p * |dotProduct x (direction y)| ^ p := by
  rw [← dot_direction x y, abs_mul, abs_of_nonneg (radius_nonneg y), Real.mul_rpow (radius_nonneg _) (abs_nonneg _)]

lemma rep_Q (μ : Measure X) (g : X → V n) (p : ℝ) (hg : Measurable g) (hp : 0 ≤ p) (x : V n) :
    Q (rep μ g p) p x = GQ μ g p x := by
  unfold Q rep GQ
  rw [integral_map (f := fun u : V n => |dotProduct x u| ^ p) (measurable_direction.comp hg).aemeasurable
    ((Real.continuous_rpow_const hp).comp (continuous_dot x).abs).aestronglyMeasurable]
  rw [den_integral _ _ (weight_measurable hg hp) (weight_nonneg g p)]
  congr 1; funext u
  exact (dot_factor p x (g u)).symm

lemma det_factor (p : ℝ) (v : Fin n → V n) :
    detAbs v ^ p = (∏ i, radius (v i) ^ p) * detAbs (fun i => direction (v i)) ^ p := by
  have h : v = fun j => radius (v j) • direction (v j) := by
    funext j; exact (direction_recover (v j)).symm
  conv_lhs => rw [h, detAbs_scale]
  simp_rw [abs_of_nonneg (radius_nonneg _)]
  rw [Real.mul_rpow (Finset.prod_nonneg fun _ _ => radius_nonneg _) (detAbs_nonneg _),
    ← Real.finsetProd_rpow Finset.univ (fun i => radius (v i)) (fun i _ => radius_nonneg _) p]

lemma rep_D (μ : Measure X) [SigmaFinite μ] (g : X → V n) (p : ℝ)
    (hg : Measurable g) (hp : 0 ≤ p) (hw : Integrable (weight g p) μ) :
    D (rep μ g p) p = GD μ g p := by
  haveI : IsFiniteMeasure (Measure.map (direction ∘ g) (den μ (weight g p))) := rep_finite μ g p hw
  unfold D rep GD
  rw [← Measure.pi_map_pi (fun i : Fin n => (measurable_direction.comp hg).aemeasurable)]
  have hm : Measurable (fun (v : Fin n → X) j => (direction ∘ g) (v j)) :=
    measurable_pi_lambda _ fun j => (measurable_direction.comp hg).comp (measurable_pi_apply j)
  rw [integral_map (f := fun v : Fin n → V n => detAbs v ^ p) hm.aemeasurable
    ((Real.continuous_rpow_const hp).comp continuous_detAbs).aestronglyMeasurable]
  rw [den_pi _ _ hw (weight_nonneg g p)]
  have hwM : Measurable (fun v : Fin n → X => ∏ i, weight g p (v i)) :=
    Finset.measurable_prod _ fun i _ => (weight_measurable hg hp).comp (measurable_pi_apply i)
  rw [den_integral _ _ hwM (fun v => Finset.prod_nonneg fun i _ => weight_nonneg g p (v i))]
  congr 1; funext v
  exact (det_factor p (fun j => g (v j))).symm
end Haddad
