import WitnessNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open MeasureTheory Set Filter Matrix
open scoped BigOperators ENNReal NNReal Topology
namespace Haddad
local instance (P : Prop) : Decidable P := Classical.propDecidable P
variable {n : ℕ}
lemma tg_norm_bound (x : V n) : ‖tg x‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr; intro i
  unfold tg; by_cases h : x ∈ active i <;> simp [h] <;> split <;> norm_num
lemma tg_support1 (x : V n) (hx : x ∉ Metric.closedBall (0:V n) 1) : tg x = 0 :=
  tg_inactive fun i hi => hx (active_subset_ball i hi)
lemma tent_support1 (x : V n) (hx : x ∉ Metric.closedBall (0:V n) 1) : tent x = 0 := by
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  simp [tent, max_eq_right (by linarith : 1-‖x‖≤0)]

-- Common bounded support of the mollified gradients; the Pi norm is the sup norm.
structure BoundedGrad (g : V n → V n) : Prop where
  gm : Measurable g
  gb : ∀ x, ‖g x‖ ≤ 1
  gs : ∀ x ∉ Metric.closedBall (0:V n) 2, g x = 0
lemma tg_bounded : BoundedGrad (tg : V n → V n) := ⟨tg_measurable,tg_norm_bound,
  fun x hx => tg_support1 x (fun h => hx (Metric.closedBall_subset_closedBall (by norm_num) h))⟩

-- Positive-kernel compactly supported mollification, with a.e. convergence of gradients.
-- Standard Sobolev approximation and Lebesgue differentiation; support and sup norm
-- bounds come from kernel support radius <=1 and averaging a function of sup norm <=1.
-- No conclusion about the affine energies or their limits is included in this input.
def MollifierSequence (n : ℕ) : Prop := ∀ (p : ℝ), 1 ≤ p → ∀ (f : V n → ℝ) (g : V n → V n),
  Sobolev p f g → NZ f → LipschitzWith 1 f →
  (∀ x ∉ Metric.closedBall (0:V n) 1, f x=0 ∧ g x=0) → (∀ x, ‖g x‖≤1) →
  ∃ (F : ℕ → V n → ℝ) (G : ℕ → V n → V n),
    (∀ k, Sobolev p (F k) (G k) ∧ ContDiff ℝ (⊤ : ℕ∞) (F k) ∧ HasCompactSupport (F k) ∧ BoundedGrad (G k)) ∧
    (∀ᶠ k in atTop, NZ (F k)) ∧ ∀ᵐ x ∂volume, Tendsto (fun k => G k x) atTop (𝓝 (g x))

lemma norm_difference_bound {g h : V n → V n} (hg : BoundedGrad g) (hh : BoundedGrad h) (x : V n) :
    ‖g x-h x‖ ≤ (Metric.closedBall (0:V n) 2).indicator (fun _=> (2:ℝ)) x := by
  by_cases hx : x ∈ Metric.closedBall (0:V n) 2
  · rw [indicator_of_mem hx]
    exact (norm_sub_le _ _).trans (by linarith [hg.gb x, hh.gb x])
  · rw [indicator_of_notMem hx, hg.gs x hx, hh.gs x hx, sub_self, norm_zero]
lemma norm_difference_integrable {g h : V n → V n} (hg : BoundedGrad g) (hh : BoundedGrad h) :
    Integrable (fun x => ‖g x-h x‖) volume := by
  have hint : Integrable ((Metric.closedBall (0:V n) 2).indicator (fun _=> (2:ℝ))) volume :=
    (integrableOn_const (measure_closedBall_lt_top.ne : (volume : Measure (V n)) (Metric.closedBall 0 2) ≠ ∞)).integrable_indicator measurableSet_closedBall
  exact hint.mono' (hg.gm.sub hh.gm).norm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, norm_nonneg] using norm_difference_bound hg hh x)
lemma error_tendsto {G : ℕ → V n → V n} {g : V n → V n}
    (hG : ∀ k, BoundedGrad (G k)) (hg : BoundedGrad g)
    (hc : ∀ᵐ x ∂volume, Tendsto (fun k => G k x) atTop (𝓝 (g x))) :
    Tendsto (fun k => ∫ x, ‖G k x - g x‖) atTop (𝓝 0) := by
  have hint : Integrable ((Metric.closedBall (0:V n) 2).indicator (fun _=> (2:ℝ))) volume :=
    (integrableOn_const (measure_closedBall_lt_top.ne : (volume : Measure (V n)) (Metric.closedBall 0 2) ≠ ∞)).integrable_indicator measurableSet_closedBall
  have h := tendsto_integral_of_dominated_convergence (f:=fun _ : V n => (0:ℝ))
    ((Metric.closedBall (0:V n) 2).indicator (fun _=> (2:ℝ)))
    (fun k => ((hG k).gm.sub hg.gm).norm.aestronglyMeasurable) hint
    (fun k => Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, norm_nonneg] using norm_difference_bound (hG k) hg x) ?_
  · simpa using h
  · filter_upwards [hc] with x hx
    simpa using (hx.sub (tendsto_const_nhds (x:=g x))).norm

lemma dot_unit_bound {x : V n} (hx : radius x=1) (v : V n) :
    |dotProduct x v| ≤ (n:ℝ)*‖v‖ := by
  unfold dotProduct
  calc
    _ ≤ ∑ i, |x i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖v‖ := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      have hi := radius_coord x i; rw [hx] at hi
      have hv : |v i|≤‖v‖ := norm_le_pi_norm v i
      simpa using mul_le_mul hi hv (abs_nonneg _) zero_le_one
    _ = _ := by simp
lemma pow_lip {p M a b : ℝ} (hp : 1 ≤ p) (ha : a∈Icc 0 M) (hb : b∈Icc 0 M) :
    |a^p - b^p| ≤ p * M^(p-1) * |a-b| := by
  have hd : ∀ x∈Icc (0:ℝ) M, HasDerivWithinAt (fun x : ℝ => x^p) (p*x^(p-1)) (Icc 0 M) x :=
    fun _ _ => (Real.hasDerivAt_rpow_const (Or.inr hp)).hasDerivWithinAt
  have hbound : ∀ x ∈ Icc (0:ℝ) M, ‖p*x^(p-1)‖ ≤ p*M^(p-1) := by
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hx.1 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 (by linarith)) (by linarith)
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound (convex_Icc 0 M) hb ha

lemma GQ_uniform_bound {g h : V n → V n} (hg : BoundedGrad g) (hh : BoundedGrad h) {p : ℝ}
    (hp : 1 ≤ p) (hgi : Integrable (weight g p) volume) (hhi : Integrable (weight h p) volume)
    {x : V n} (hx : radius x=1) :
    |GQ volume g p x-GQ volume h p x| ≤ (p*(n:ℝ)^(p-1)*(n:ℝ)) * (∫ u, ‖g u-h u‖) := by
  have hp0 : 0 ≤ p := by linarith
  have H : ∀ u, |(|dotProduct x (g u)|)^p-(|dotProduct x (h u)|)^p| ≤
      (p*(n:ℝ)^(p-1)*(n:ℝ))*‖g u-h u‖ := by
    intro u
    have ha : |dotProduct x (g u)| ∈ Icc (0:ℝ) n :=
      ⟨abs_nonneg _, (dot_unit_bound hx (g u)).trans (by simpa using mul_le_mul_of_nonneg_left (hg.gb u) (by positivity : 0≤(n:ℝ)))⟩
    have hb : |dotProduct x (h u)| ∈ Icc (0:ℝ) n :=
      ⟨abs_nonneg _, (dot_unit_bound hx (h u)).trans (by simpa using mul_le_mul_of_nonneg_left (hh.gb u) (by positivity : 0≤(n:ℝ)))⟩
    have hdiff : |(|dotProduct x (g u)|)-(|dotProduct x (h u)|)| ≤ (n:ℝ)*‖g u-h u‖ := by
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      rw [← dotProduct_sub]; exact dot_unit_bound hx _
    exact (pow_lip hp ha hb).trans ((mul_le_mul_of_nonneg_left hdiff (by positivity : 0≤p*(n:ℝ)^(p-1))).trans_eq (by ring))
  have ig := GQ_integrable g p hg.gm hp0 hgi x
  have ih := GQ_integrable h p hh.gm hp0 hhi x
  unfold GQ
  rw [← integral_sub ig ih, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  apply integral_mono ((ig.sub ih).norm) ((norm_difference_integrable hg hh).const_mul _)
  intro u; simpa [Real.norm_eq_abs] using H u

lemma GQ_measurable {g : V n → V n} (hg : Measurable g) {p : ℝ} (hp : 0≤p) : Measurable (GQ volume g p) := by
  have hm : Measurable (fun z : V n × V n => |dotProduct z.1 (g z.2)|^p) := by
    unfold dotProduct
    apply (Real.continuous_rpow_const hp).measurable.comp
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

end Haddad
