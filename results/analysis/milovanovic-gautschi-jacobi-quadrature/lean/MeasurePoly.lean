import PolyBase
import MeasureBase
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
open MeasureTheory Set Filter Polynomial
open scoped ENNReal
namespace JacobiQuad
noncomputable section

/-- A finite nonzero measure, absolutely continuous with Lebesgue measure and supported
in the open interval; these properties hold for every admissible beta measure. -/
structure IntervalMeasure (μ : Measure ℝ) : Prop where
  finite : IsFiniteMeasure μ
  ac : μ ≪ volume
  ae01 : ∀ᵐ x ∂μ, x∈Ioo (0:ℝ) 1
  ne_zero : μ ≠ 0
lemma beta_interval (D : BetaFacts) {A B : ℝ} (ha : 0<A) (hb : 0<B) : IntervalMeasure (mu A B) :=
  ⟨betaFinite D ha hb, mu_ac A B,mu_ae A B,mu_ne_zero D ha hb⟩

lemma integrable_bounded {μ : Measure ℝ} (D : IntervalMeasure μ) {f : ℝ→ℝ}
    (hm : Measurable f) (hc : ContinuousOn f (Icc 0 1)) : Integrable f μ := by
  letI := D.finite
  obtain ⟨C,hC⟩ := bddAbove_def.mp (isCompact_Icc.bddAbove_image hc.norm)
  apply (integrable_const C).mono' hm.aestronglyMeasurable
  filter_upwards [D.ae01] with x hx
  exact hC _ ⟨x,⟨hx.1.le,hx.2.le⟩,rfl⟩
lemma poly_integrable {μ : Measure ℝ} (D : IntervalMeasure μ) (F : ℝ[X]) :
    Integrable (fun x => F.eval x) μ :=
  integrable_bounded D F.continuous.measurable F.continuousOn
lemma res_integrable {μ : Measure ℝ} (D : IntervalMeasure μ) (F : ℝ[X]) {z : ℝ}
    (hz : z<0 ∨ 1<z) : Integrable (fun x => F.eval x/|z-x|) μ := by
  apply integrable_bounded D (by fun_prop)
  apply F.continuousOn.div (by fun_prop)
  intro x hx
  exact abs_ne_zero.mpr (sub_ne_zero.mpr (by rcases hz with h0|h1 <;> linarith [hx.1,hx.2]))
lemma rp_nonzero_ae {μ : Measure ℝ} (D : IntervalMeasure μ) (s : Finset ℝ) :
    ∀ᵐ x ∂μ, (rp s).eval x ≠ 0 := by
  have H : μ (s:Set ℝ)=0 := D.ac (Finset.measure_zero s volume)
  filter_upwards [compl_mem_ae_iff.mpr H] with x hx
  rw [ne_eq,rp_eval_zero_iff]
  exact hx

lemma strict_integral {μ : Measure ℝ} (hne : μ ≠ 0) {f : ℝ→ℝ}
    (hi : Integrable f μ) (hp : ∀ᵐ x ∂μ, 0<f x) : 0<∫ x, f x ∂μ := by
  have hn : 0 ≤ᵐ[μ] f := hp.mono fun _ hx => hx.le
  apply (integral_pos_iff_support_of_nonneg_ae hn hi).2
  have hs : Function.support f =ᵐ[μ] (univ:Set ℝ) := by
    filter_upwards [hp] with x hx
    apply propext
    change (f x ≠ 0) ↔ True
    simp [hx.ne']
  rw [measure_congr hs]
  exact Measure.measure_univ_pos.mpr hne

lemma square_int_pos {μ : Measure ℝ} (D : IntervalMeasure μ) (s : Finset ℝ) :
    0<∫ x, (rp s).eval x ^ 2 ∂μ := by
  apply strict_integral D.ne_zero
  · exact (poly_integrable D (rp s ^ 2)).congr (Filter.Eventually.of_forall fun x => by dsimp; rw [eval_pow])
  · filter_upwards [rp_nonzero_ae D s] with x hx
    exact sq_pos_of_ne_zero hx
lemma square_res_pos {μ : Measure ℝ} (D : IntervalMeasure μ) (s : Finset ℝ) {z : ℝ}
    (hz : z<0 ∨ 1<z) : 0<∫ x, (rp s).eval x^2/|z-x| ∂μ := by
  apply strict_integral D.ne_zero
  · exact (res_integrable D (rp s^2) hz).congr (Filter.Eventually.of_forall fun x => by dsimp; rw [eval_pow])
  · filter_upwards [rp_nonzero_ae D s,D.ae01] with x hn hx
    have H : 0 < |z-x| := abs_pos.mpr (sub_ne_zero.mpr (by rcases hz with hh|hh <;> linarith [hx.1,hx.2]))
    exact div_pos (sq_pos_of_ne_zero hn) H

/-- Gaussian (degree < 2m) exactness and positivity; the actual nodes are supplied by Jacobi theory. -/
structure Gauss (μ : Measure ℝ) (s : Finset ℝ) where
  w : ℝ → ℝ
  pos : ∀ v∈s, 0<w v
  exact_poly : ∀ F : ℝ[X], F.natDegree<2*s.card → (∫ x, F.eval x ∂μ)=∑ v∈s,w v * F.eval v
lemma gauss_zero {μ : Measure ℝ} {s : Finset ℝ} (G : Gauss μ s) (F : ℝ[X])
    (hd : F.natDegree<2*s.card) (hz : ∀ v∈s, F.eval v=0) :
    (∫ x, F.eval x ∂μ)=0 := by
  rw [G.exact_poly F hd]
  exact Finset.sum_eq_zero (fun x hx=>by rw [hz x hx,mul_zero])
end
end JacobiQuad
