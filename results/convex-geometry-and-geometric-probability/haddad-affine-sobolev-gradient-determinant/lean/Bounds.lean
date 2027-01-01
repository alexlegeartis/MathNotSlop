import Moments

noncomputable section
open MeasureTheory Set Filter Matrix
open scoped BigOperators ENNReal NNReal Topology
namespace Haddad
variable {n : ℕ}
variable {μ : Measure (V n)} [IsFiniteMeasure μ]
-- Classical Hadamard determinant inequality in real coordinates. Lange 2014, eq. (1).
def HadamardBound (n : ℕ) : Prop := ∀ v : Fin n → V n, detAbs v ≤ ∏ i, radius (v i)
lemma unit_tuple (hu : UnitMeasure μ) : ∀ᵐ v : Fin n → V n ∂Measure.pi (fun _ => μ), ∀ j, radius (v j) = 1 := by
  exact ae_all_iff.mpr (fun j => (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n => μ) (i:=j)) hu)
lemma det_unit_bound (had : HadamardBound n) (hu : UnitMeasure μ) :
    ∀ᵐ v : Fin n → V n ∂Measure.pi (fun _ => μ), detAbs v ≤ 1 := by
  filter_upwards [unit_tuple hu] with v hv
  have h := had v; simpa [hv] using h

lemma int_det_power (had : HadamardBound n) (hu : UnitMeasure μ) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun v : Fin n → V n => detAbs v ^ p) (Measure.pi (fun _ => μ)) := by
  refine (integrable_const (1:ℝ)).mono' (((Real.continuous_rpow_const hp).comp continuous_detAbs).aestronglyMeasurable) ?_
  filter_upwards [det_unit_bound had hu] with v hv
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (detAbs_nonneg v) _)]
  simpa using Real.rpow_le_rpow (detAbs_nonneg v) hv hp

lemma D_large (had : HadamardBound n) (hu : UnitMeasure μ) (hi : Isotropic μ) {p : ℝ} (hp : 2 ≤ p) :
    D μ p ≤ n.factorial := by
  rw [← second_moment hu hi]
  unfold D
  apply integral_mono_ae (int_det_power had hu (by linarith)) (int_det_power had hu (by norm_num))
  filter_upwards [det_unit_bound had hu] with v hv
  exact Real.rpow_le_rpow_of_exponent_ge' (detAbs_nonneg v) hv (by norm_num) hp

lemma product_mass (hu : UnitMeasure μ) (hi : Isotropic μ) :
    (Measure.pi (fun _ : Fin n => μ)).real Set.univ = (n:ℝ)^n := by
  rw [measureReal_def, Measure.pi_univ, ENNReal.toReal_prod]
  simp [← measureReal_def, iso_mass hu hi]

lemma D_small (had : HadamardBound n) (hu : UnitMeasure μ) (hi : Isotropic μ)
    {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    (D μ p) ^ (1 / p) ≤ Real.sqrt n.factorial * (n:ℝ) ^ ((n:ℝ) * (1/p - 1/2)) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let f : (Fin n → V n) → ℝ := fun v => detAbs v ^ p
  let g : (Fin n → V n) → ℝ := fun _ => 1
  let a : ℝ := 2/p
  let b : ℝ := 2/(2-p)
  have ha : 1 < a := by dsimp [a]; rw [lt_div_iff₀ hp]; linarith
  have hab : a.HolderConjugate b := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨ha, ?_⟩
    dsimp [a,b]; field_simp; ring
  have hfm : MemLp f (ENNReal.ofReal a) ν := by
    refine MemLp.of_bound (((Real.continuous_rpow_const hp.le).comp continuous_detAbs).aestronglyMeasurable) 1 ?_
    filter_upwards [det_unit_bound had hu] with v hv
    change ‖detAbs v ^ p‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (detAbs_nonneg v) _)]
    simpa using Real.rpow_le_rpow (detAbs_nonneg v) hv hp.le
  have hgm : MemLp g (ENNReal.ofReal b) ν := memLp_const _
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hab
    (Filter.Eventually.of_forall (fun v => Real.rpow_nonneg (detAbs_nonneg v) _))
    (Filter.Eventually.of_forall (fun _ => zero_le_one)) hfm hgm
  have hpa : p*a=2 := by dsimp [a]; field_simp
  have hf2 : (∫ v, f v ^ a ∂ν) = D μ 2 := by
    unfold D f; apply integral_congr_ae; filter_upwards with v; rw [← Real.rpow_mul (detAbs_nonneg v), hpa]
  have hg1 : (∫ v, g v ^ b ∂ν) = (n:ℝ)^n := by
    simp [g, ν, product_mass hu hi]
  have hfg : (∫ v, f v * g v ∂ν) = D μ p := by simp [D,f,g,ν]
  rw [hf2,hg1,hfg,second_moment hu hi] at h
  have hh := Real.rpow_le_rpow (D_nonneg μ p) h (by positivity : 0 ≤ 1/p)
  rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity : 0 ≤ (n.factorial:ℝ)),
    ← Real.rpow_mul (by positivity : 0 ≤ (n:ℝ)^n),
    ← Real.rpow_natCast_mul (by positivity : 0 ≤ (n:ℝ))] at hh
  have h1 : (1 / a) * (1 / p) = (1/2:ℝ) := by dsimp [a]; field_simp
  have h2 : (n:ℝ) * (1 / b * (1 / p)) = (n:ℝ) * (1/p - 1/2) := by
    dsimp [b]
    field_simp <;> ring
  rw [h1,h2,← Real.sqrt_eq_rpow] at hh
  exact hh

end Haddad
