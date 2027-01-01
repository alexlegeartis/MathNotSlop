import Weighted

noncomputable section
open MeasureTheory Set Filter Matrix
open scoped BigOperators ENNReal NNReal Topology
namespace Haddad
variable {n : ℕ} {X : Type*} [MeasurableSpace X]
def AG (A : Matrix (Fin n) (Fin n) ℝ) (g : X → V n) : X → V n := fun u => A *ᵥ g u
lemma AG_measurable (A : Matrix (Fin n) (Fin n) ℝ) {g : X → V n} (hg : Measurable g) : Measurable (AG A g) := by
  have hc : Continuous (fun x : V n => A *ᵥ x) := by
    apply continuous_pi; intro i; unfold Matrix.mulVec dotProduct; fun_prop
  exact hc.measurable.comp hg

def GK (μ : Measure X) (g : X → V n) (p : ℝ) : Set (V n) := {x | GQ μ g p x ≤ 1}
def GKV (μ : Measure X) (g : X → V n) (p : ℝ) : ℝ := (volume (GK μ g p)).toReal
lemma GKV_nonneg (μ : Measure X) (g : X → V n) (p : ℝ) : 0 ≤ GKV μ g p := ENNReal.toReal_nonneg
lemma rep_K (μ : Measure X) (g : X → V n) (p : ℝ) (hg : Measurable g) (hp : 0 ≤ p) :
    K (rep μ g p) p = GK μ g p := by
  ext x; simp [K,GK,rep_Q μ g p hg hp x]
lemma rep_KV (μ : Measure X) (g : X → V n) (p : ℝ) (hg : Measurable g) (hp : 0 ≤ p) :
    KV (rep μ g p) p = GKV μ g p := by rw [KV,rep_K μ g p hg hp,GKV]

lemma GQ_AG (μ : Measure X) (g : X → V n) (p : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x : V n) :
    GQ μ (AG A g) p x = GQ μ g p (Aᵀ *ᵥ x) := by
  unfold GQ AG
  congr 1; funext u
  rw [← dotProduct_transpose_mulVec A (g u) x, dotProduct_comm (g u) (Aᵀ *ᵥ x)]
lemma GD_AG (μ : Measure X) (g : X → V n) (p : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    GD μ (AG A g) p = |A.det| ^ p * GD μ g p := by
  unfold GD AG
  simp_rw [detAbs_trans A, Real.mul_rpow (abs_nonneg _) (detAbs_nonneg _), integral_const_mul]
lemma GK_AG (μ : Measure X) (g : X → V n) (p : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    GK μ (AG A g) p = (Aᵀ.toLin') ⁻¹' GK μ g p := by
  ext x; change GQ μ (AG A g) p x ≤ 1 ↔ GQ μ g p (Aᵀ *ᵥ x) ≤ 1
  rw [GQ_AG]
lemma GKV_AG (μ : Measure X) (g : X → V n) (p : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : A.det ≠ 0) : GKV μ (AG A g) p = |A.det|⁻¹ * GKV μ g p := by
  have hdt : LinearMap.det Aᵀ.toLin' ≠ 0 := by simpa [LinearMap.det_toLin'] using ha
  unfold GKV
  rw [GK_AG, Measure.addHaar_preimage_linearMap volume hdt, LinearMap.det_toLin', Matrix.det_transpose,
    abs_inv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _))]
lemma GD_nonneg (μ : Measure X) (g : X → V n) (p : ℝ) : 0 ≤ GD μ g p :=
  integral_nonneg fun _ => Real.rpow_nonneg (detAbs_nonneg _) _
lemma invariance (μ : Measure X) (g : X → V n) {p : ℝ} (hp : 0 < p)
    (A : Matrix (Fin n) (Fin n) ℝ) (ha : A.det ≠ 0) :
    GKV μ (AG A g) p * (GD μ (AG A g) p) ^ (1/p) = GKV μ g p * (GD μ g p) ^ (1/p) := by
  rw [GKV_AG _ _ _ _ ha, GD_AG, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (GD_nonneg _ _ _),
      ← Real.rpow_mul (abs_nonneg _)]
  have he : p*(1/p)=1 := by field_simp
  rw [he, Real.rpow_one]
  calc
    _ = (|A.det|⁻¹ * |A.det|) * (GKV μ g p * GD μ g p ^ (1/p)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr ha), one_mul]

-- A finite coordinate majorant for the transformed radial weight.
def matBound (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, |A i j|
lemma matBound_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ matBound A := by
  unfold matBound; positivity
lemma coord_AG_bound (A : Matrix (Fin n) (Fin n) ℝ) (x : V n) (i : Fin n) :
    |(A *ᵥ x) i| ≤ matBound A * radius x := by
  unfold Matrix.mulVec dotProduct
  calc
    |∑ j, A i j * x j| ≤ ∑ j, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * radius x := Finset.sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (radius_coord x j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * radius x := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f:=fun i => ∑ j, |A i j|) (fun _ _ => by positivity) (Finset.mem_univ _)) (radius_nonneg _)
lemma radius_AG_bound (A : Matrix (Fin n) (Fin n) ℝ) (x : V n) :
    radius (A *ᵥ x) ≤ (Real.sqrt n * matBound A) * radius x := by
  unfold radius at ⊢
  -- keep the right radius abstract
  change Real.sqrt (∑ i, ((A *ᵥ x) i)^2) ≤ (Real.sqrt n * matBound A) * radius x
  have h0 := matBound_nonneg A
  have h1 := radius_nonneg x
  calc
    _ ≤ Real.sqrt (∑ _i : Fin n, (matBound A * radius x)^2) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum; intro i _
      have hh := coord_AG_bound A x i
      have hh' : 0 ≤ matBound A * radius x := by positivity
      nlinarith [sq_abs ((A *ᵥ x) i), abs_nonneg ((A *ᵥ x) i)]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
      ring
lemma weight_AG_integrable (μ : Measure X) {g : X → V n} (hg : Measurable g) {p : ℝ}
    (hp : 0 ≤ p) (hw : Integrable (weight g p) μ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (weight (AG A g) p) μ := by
  apply (hw.const_mul ((Real.sqrt n * matBound A)^p)).mono'
    (weight_measurable (AG_measurable A hg) hp).aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ _ _)]
  unfold weight AG
  exact (Real.rpow_le_rpow (radius_nonneg _) (radius_AG_bound A (g u)) hp).trans_eq
    (Real.mul_rpow (by positivity [matBound_nonneg A]) (radius_nonneg _) )

-- Precisely the change-of-basis form of Schechtman--Zvavitch, Theorem 2.1 / Eq. (2.1),
-- attributed there to Lewis for p>=1. The input is nondegenerate in every direction.
def LewisChange (n : ℕ) : Prop := ∀ (g : V n → V n) (p : ℝ), 0 < p → Measurable g →
    Integrable (weight g p) volume → (∀ x ≠ 0, 0 < GQ volume g p x) →
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.det ≠ 0 ∧
      ∀ i j : Fin n, (∫ u, radius (AG A g u) ^ (p-2) * AG A g u i * AG A g u j) = if i=j then 1 else 0
lemma iso_weight_factor (p : ℝ) (v : V n) (i j : Fin n) :
    radius v ^ p * ((direction v i) * (direction v j)) = radius v ^ (p-2) * v i * v j := by
  by_cases hv : v = 0
  · simp [hv, direction]
  · rw [Real.rpow_sub (radius_pos hv), Real.rpow_two]
    simp only [direction, Pi.smul_apply, smul_eq_mul]
    field_simp [(radius_pos hv).ne']
    <;> ring
lemma isotropic_rep (μ : Measure X) (g : X → V n) (p : ℝ) (hg : Measurable g) (hp : 0 ≤ p)
    (h : ∀ i j : Fin n, (∫ u, radius (g u) ^ (p-2) * g u i * g u j ∂μ) = if i=j then 1 else 0) :
    Isotropic (rep μ g p) := by
  intro i j
  unfold rep
  rw [integral_map (f:=fun v : V n => v i * v j) (measurable_direction.comp hg).aemeasurable (by fun_prop),
    den_integral _ _ (weight_measurable hg hp) (weight_nonneg g p)]
  simp_rw [Function.comp_apply, weight, iso_weight_factor]
  exact h i j
end Haddad
