import PeriodicMoments
import Mathlib.Data.EReal.Operations
open scoped ENNReal NNReal Topology
open Filter Set Function MeasureTheory
namespace Junk
noncomputable section

/-- Nonnegative extended convex test on the nonnegative half-line, with
    the usual convex combinations. This allows value +infty, including at a
    boundary, so its negative represents the source's possible -infty tests. -/
def ExtendedConvex (g : ℝ≥0→ℝ≥0∞) : Prop :=
  Measurable g ∧ ∀ x y : ℝ≥0, ∀ θ : ℝ≥0, θ≤1 →
    g (θ*x+(1-θ)*y)≤(θ:ℝ≥0∞)*g x+((1-θ:ℝ≥0):ℝ≥0∞)*g y

def CallCompare {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω→ℝ≥0∞) : Prop :=
  ∀ B : ℝ, (∫⁻ w, ENNReal.ofReal (sl B (X w).toReal) ∂μ)≤
    ∫⁻ w, ENNReal.ofReal (sl B (Y w).toReal) ∂μ

def ExtendedConvexCompare {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω→ℝ≥0∞) : Prop :=
  ∀ g : ℝ≥0→ℝ≥0∞, ExtendedConvex g →
    (∫⁻ w,g (X w).toNNReal ∂μ)≤∫⁻ w,g (Y w).toNNReal ∂μ

/-- Standard scalar convex-order characterization for integrable equal-mean
    variables (Shaked–Shanthikumar, Stochastic Orders, Th3.A.1 and Strassen form
    Th3.A.4; Junk's Remark 3.3). The martingale form covers extended convex
    tests as well. This is solely an interpretation bridge, separate from the
    premise-free universal stop-loss theorem. -/
def CallOrderPrior : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
    ∀ X Y : Ω→ℝ≥0∞, Measurable X → Measurable Y →
    (∫⁻ w,X w ∂μ)=(∫⁻ w,Y w ∂μ) → (∫⁻ w,X w ∂μ)<⊤ →
    (CallCompare μ X Y ↔ ExtendedConvexCompare μ X Y)

/-- Every proper concave test f : [0,infty) -> [-infty,infty) has an affine
    majorant L by the supporting-line theorem on its effective domain
    (the singleton case is immediate). Its deficit g=L-f is a nonnegative
    extended convex function. Conversely each such g and affine L give a
    source concave test. The identically -infty test is automatic. -/
structure ConcaveTest where
  slope : ℝ
  intercept : ℝ
  deficit : ℝ≥0→ℝ≥0∞
  convex : ExtendedConvex deficit

def ConcaveTest.value (f : ConcaveTest) (z : ℝ≥0) : EReal :=
  ((f.slope*(z:ℝ)+f.intercept:ℝ):EReal)-(f.deficit z:EReal)

/-- For an integrable nonnegative X, the expectation of the (possibly
    -infty-valued) test is the finite affine expectation minus the
    nonnegative extended integral. No undefined infinity subtraction. -/
def expectedConcave {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω→ℝ≥0∞) (f : ConcaveTest) : EReal :=
  ((f.slope*(∫⁻ w,X w ∂μ).toReal+f.intercept:ℝ):EReal) -
    ((∫⁻ w,f.deficit (X w).toNNReal ∂μ):EReal)

/-- Exactly the SOURCE direction: all concave expectations of Y are at
    most the corresponding ones of X, i.e. Y <=cv X. -/
def SourceConcaveCompare {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y X : Ω→ℝ≥0∞) : Prop :=
  ∀ f : ConcaveTest, expectedConcave μ Y f≤expectedConcave μ X f

theorem source_order_iff_call (hPrior : CallOrderPrior) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (hμ : IsProbabilityMeasure μ) (X Y : Ω→ℝ≥0∞)
    (hX : Measurable X) (hY : Measurable Y)
    (hm : (∫⁻ w,X w ∂μ)=(∫⁻ w,Y w ∂μ)) (hf : (∫⁻ w,X w ∂μ)<⊤) :
    SourceConcaveCompare μ Y X ↔ CallCompare μ X Y := by
  rw [hPrior Ω μ hμ X Y hX hY hm hf]
  constructor
  · intro h g hg
    let f : ConcaveTest := ⟨0,0,g,hg⟩
    have H := h f
    simp [expectedConcave,f,sub_eq_add_neg] at H
    exact H
  · intro h f
    have H := h f.deficit f.convex
    have H' := EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr H)
    unfold expectedConcave
    simp only [hm,sub_eq_add_neg]
    exact add_le_add_right H' _

def SourceFullUniversal (n : ℕ) (p q : Law ℤ) : Prop :=
  ∀ (μ : Measure FullEnv), IsProbabilityMeasure μ → FullAdmissible n μ →
    SourceConcaveCompare μ (fun W => partition q (restrictEnv n W))
      (fun W => partition p (restrictEnv n W))

theorem full_partition_mean (n : ℕ) (μ : Measure FullEnv) (h : FullAdmissible n μ) (p : Law ℤ) :
    (∫⁻ W,partition p (restrictEnv n W) ∂μ)=∫⁻ W, (∏ s : Fin n,(W s.val 0:ℝ≥0∞)) ∂μ := by
  have H := partition_mean (μ.map (restrictEnv n)) (restrict_admissible n μ h) p
  rw [lintegral_map (partition_measurable p) (restrict_measurable n),
    lintegral_map (zeroEnergy_measurable n) (restrict_measurable n)] at H
  exact H

theorem source_full_iff (hPrior : CallOrderPrior) (n : ℕ) (p q : Law ℤ) :
    SourceFullUniversal n p q ↔ FullUniversal n p q := by
  constructor
  · intro h μ hμ hAd
    apply (source_order_iff_call hPrior μ hμ
      (fun W => partition p (restrictEnv n W)) (fun W => partition q (restrictEnv n W))
      ((partition_measurable p).comp (restrict_measurable n))
      ((partition_measurable q).comp (restrict_measurable n))
      ((full_partition_mean n μ hAd p).trans (full_partition_mean n μ hAd q).symm)
      (by rw [full_partition_mean n μ hAd p]; exact hAd.2)).mp
    exact h μ hμ hAd
  · intro h μ hμ hAd
    apply (source_order_iff_call hPrior μ hμ
      (fun W => partition p (restrictEnv n W)) (fun W => partition q (restrictEnv n W))
      ((partition_measurable p).comp (restrict_measurable n))
      ((partition_measurable q).comp (restrict_measurable n))
      ((full_partition_mean n μ hAd p).trans (full_partition_mean n μ hAd q).symm)
      (by rw [full_partition_mean n μ hAd p]; exact hAd.2)).mpr
    exact h μ hμ hAd

def SourcePeriodicComparison (n N : ℕ) [NeZero N] (p q : Law ℤ) : Prop :=
  ∀ (f : ZMod N→ℝ), (∀ j,0<f j) →
    SourceConcaveCompare (periodicMeasure n f) (partition q) (partition p)

theorem source_periodic_iff (hPrior : CallOrderPrior) (n : ℕ) {N : ℕ} [NeZero N] (p q : Law ℤ) :
    SourcePeriodicComparison n N p q ↔ PeriodicComparison n N p q := by
  have H (f : ZMod N→ℝ) := source_order_iff_call hPrior (periodicMeasure n f)
    (periodic_probability n f) (partition p) (partition q)
    (partition_measurable p) (partition_measurable q)
    ((partition_mean _ (periodic_admissible n f) p).trans (partition_mean _ (periodic_admissible n f) q).symm)
    (partition_finite_mean _ (periodic_admissible n f) p)
  exact ⟨fun h f hf => (H f).mp (h f hf),fun h f hf => (H f).mpr (h f hf)⟩

/-- Whole original source criterion, with the classical order-definition
    equivalence made explicit as its only premise. The stop-loss criterion
    pinned_full_universal itself needs no external argument. -/
theorem pinned_source_theorem (hPrior : CallOrderPrior) (n : ℕ) (p q : Law ℤ) :
    (SourceFullUniversal (n+1) p q ↔ ConvolutionOrder p q) ∧
    ((∀ k : ℕ, SourcePeriodicComparison n (k+1) p q) ↔ ConvolutionOrder p q) := by
  constructor
  · exact (source_full_iff hPrior _ _ _).trans (pinned_full_universal n p q)
  · exact ⟨fun h => (pinned_criterion n p q).2.mp (fun k => (source_periodic_iff hPrior n p q).mp (h k)),
    fun h k => (source_periodic_iff hPrior n p q).mpr ((pinned_criterion n p q).2.mpr h k)⟩

theorem pinned_source_single_period (hPrior : CallOrderPrior) (n : ℕ) {N : ℕ} [NeZero N]
    {K : ℤ} (hK : 1≤K) (hN : 6*K<(N:ℤ)) (p q : Law ℤ) (hp : Supported K p) (hq : Supported K q) :
    SourcePeriodicComparison n N p q ↔ ConvolutionOrder p q :=
  (source_periodic_iff hPrior n p q).trans (pinned_single_period n hK hN p q hp hq)

theorem pinned_source_refutation (hPrior : CallOrderPrior) (n : ℕ) :
    ∃ p q : Law ℤ, Supported 1 p ∧ Supported 1 q ∧ SymUnimodal p ∧ SymUnimodal q ∧
      MajorizedK 1 p q ∧ ¬SourceFullUniversal (n+1) p q := by
  obtain ⟨p,q,hp,hq,hsp,hsq,hm,hn⟩ := pinned_full_refutation n
  exact ⟨p,q,hp,hq,hsp,hsq,hm,fun h => hn ((source_full_iff hPrior _ _ _).mp h)⟩

end
end Junk

