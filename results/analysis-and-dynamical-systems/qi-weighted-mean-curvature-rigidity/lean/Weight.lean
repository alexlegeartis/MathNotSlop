import Core
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
namespace Qi
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable def prim (p z : ℝ→ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..x, p u * z u ^ k
noncomputable def dm (p z : ℝ→ℝ) (k : ℕ) (x y : ℝ) : ℝ :=
  prim p z k y - prim p z k x
noncomputable def weight (p : ℝ→ℝ) (x y : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc x y)).withDensity (fun u => ENNReal.ofReal (p u))
def Good (p z : ℝ→ℝ) (x : ℝ) : Prop :=
  ∀ k : ℕ, HasDerivAt (prim p z k) (p x*z x^k) x
variable {p z : ℝ→ℝ} {a b : ℝ}
lemma poly_int (hp : Integrable p) (hz : Measurable z) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ u, |z u| ≤ B) (k : ℕ) :
    Integrable (fun u => p u*z u^k) := by
  apply hp.mul_bdd (c:=B^k) (by fun_prop)
  refine Eventually.of_forall fun u => ?_
  rw [norm_pow,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb u) _
lemma good_ae (hp : Integrable p) (hz : Measurable z) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ u, |z u| ≤ B) :
    ∀ᵐ u ∂volume, Good p z u := by
  unfold Good
  rw [ae_all_iff]
  intro k
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (poly_int hp hz hB hb k).locallyIntegrable] with u hu
  exact hu 0
lemma prim_cont (hp : Integrable p) (hz : Measurable z) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ u, |z u| ≤ B) (k : ℕ) : Continuous (prim p z k) :=
  (poly_int hp hz hB hb k).continuous_primitive 0
lemma dm_integral (hp : Integrable p) (hz : Measurable z) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ u, |z u| ≤ B) (k : ℕ) (x y : ℝ) :
    dm p z k x y = ∫ u in x..y, p u*z u^k := by
  unfold dm prim
  exact intervalIntegral.integral_interval_sub_left
    (poly_int hp hz hB hb k).intervalIntegrable (poly_int hp hz hB hb k).intervalIntegrable
lemma P_eq (p z : ℝ→ℝ) : prim p z 0 = fun x => ∫u in (0:ℝ)..x, p u := by
  funext x; simp [prim]
lemma mass_eq (hp : Integrable p) (x y : ℝ) :
    dm p z 0 x y = ∫u in x..y, p u := by
  unfold dm; rw [P_eq]
  exact intervalIntegral.integral_interval_sub_left hp.intervalIntegrable hp.intervalIntegrable
lemma P_mono (hp : Integrable p) (hn : ∀ u, 0 ≤ p u) : Monotone (prim p z 0) := by
  intro x y hxy
  have H := intervalIntegral.integral_nonneg (μ:=volume) hxy (fun u _ => hn u)
  rw [← mass_eq (z:=z) hp] at H
  exact sub_nonneg.mp H
lemma weight_finite (hp : Integrable p) (hn : ∀ u, 0 ≤ p u) (x y : ℝ) :
    IsFiniteMeasure (weight p x y) := by
  unfold weight
  apply isFiniteMeasure_withDensity
  exact (lintegral_ofReal_ne_top_iff_integrable (hp.restrict (s:=Ioc x y)).aestronglyMeasurable
    (Eventually.of_forall hn)).2 hp.restrict
lemma weight_int (hp : Integrable p) (hn : ∀ u, 0 ≤ p u) {x y : ℝ}
    (hxy : x ≤ y) (g : ℝ→ℝ) :
    ∫ u, g u ∂weight p x y = ∫ u in x..y, p u*g u := by
  unfold weight
  rw [integral_withDensity_eq_integral_toReal_smul₀ (hp.restrict (s:=Ioc x y)).aemeasurable.ennreal_ofReal
    (Eventually.of_forall (fun u => ENNReal.ofReal_lt_top)) g,
    intervalIntegral.integral_of_le hxy]
  congr 1
  funext u; simp [ENNReal.toReal_ofReal (hn u),smul_eq_mul]
lemma weight_mass (hp : Integrable p) (hn : ∀ u,0≤p u) {x y : ℝ}
    (hxy : x ≤ y) : (weight p x y).real univ = dm p z 0 x y := by
  have H := weight_int hp hn hxy (fun _ => (1:ℝ))
  rw [integral_const] at H
  simp only [smul_eq_mul,mul_one] at H
  rw [mass_eq hp]
  exact H
lemma weight_ne (hp : Integrable p) (hn : ∀ u,0≤p u) {x y : ℝ}
    (hxy : x ≤ y) (hpos : 0 < dm p z 0 x y) : weight p x y ≠ 0 := by
  intro he
  have H := weight_mass (z:=z) hp hn hxy
  rw [he] at H
  simp at H
  linarith
lemma rat0_weight (hp : Integrable p) (hn : ∀ u,0≤p u)
    (hz : Measurable z) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ u,|z u|≤B)
    {x y : ℝ} (hxy : x ≤ y) (k : ℕ) :
    rat z (weight p x y) k 0 = dm p z k x y / dm p z 0 x y := by
  rw [rat_at0, weight_mass (z:=z) hp hn hxy, weight_int hp hn hxy,← dm_integral hp hz hB hb k x y]
end Qi
