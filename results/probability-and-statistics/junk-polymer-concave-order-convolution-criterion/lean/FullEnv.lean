import Criterion
import Counter
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset MeasureTheory
namespace Junk
noncomputable section

/-- Entire countable time/space field of finite nonnegative weights. -/
abbrev FullEnv := ℕ→ℤ→ℝ≥0

def restrictEnv (n : ℕ) (W : FullEnv) : Env n := fun s i => W s.val i
def extendEnv (n : ℕ) (W : Env n) : FullEnv := fun s i => if h : s<n then W ⟨s,h⟩ i else 1
def fullShift (h : ℕ→ℤ) (W : FullEnv) : FullEnv := fun s i => W s (i+h s)

theorem restrict_measurable (n : ℕ) : Measurable (restrictEnv n) := by
  apply measurable_pi_lambda; intro s
  exact measurable_pi_apply s.val

theorem extend_measurable (n : ℕ) : Measurable (extendEnv n) := by
  apply measurable_pi_lambda; intro s
  apply measurable_pi_lambda; intro i
  by_cases hs : s<n
  · have H : (fun W : Env n => extendEnv n W s i) = (fun W => W ⟨s,hs⟩ i) := by funext W; simp [extendEnv,hs]
    rw [H]
    exact (measurable_pi_apply i : Measurable (fun f : ℤ→ℝ≥0 => f i)).comp (measurable_pi_apply (⟨s,hs⟩:Fin n))
  · have H : (fun W : Env n => extendEnv n W s i) = (fun _ => (1:ℝ≥0)) := by funext W; simp [extendEnv,hs]
    rw [H]; exact measurable_const

theorem fullShift_measurable (h : ℕ→ℤ) : Measurable (fullShift h) := by
  apply measurable_pi_lambda; intro s
  apply measurable_pi_lambda; intro i
  exact (measurable_pi_apply (i+h s)).comp (measurable_pi_apply s)

theorem restrict_extend (n : ℕ) (W : Env n) : restrictEnv n (extendEnv n W)=W := by
  funext s i
  simp [restrictEnv,extendEnv,s.isLt]

def FullAdmissible (n : ℕ) (μ : Measure FullEnv) : Prop :=
  (∀ h : ℕ→ℤ, μ.map (fullShift h)=μ) ∧
  (∫⁻ W, (∏ s : Fin n,(W s.val 0:ℝ≥0∞)) ∂μ)<⊤

def FullUniversal (n : ℕ) (p q : Law ℤ) : Prop :=
  ∀ (μ : Measure FullEnv), IsProbabilityMeasure μ → FullAdmissible n μ → ∀ B,
    (∫⁻ W, loss p B (restrictEnv n W) ∂μ)≤∫⁻ W,loss q B (restrictEnv n W) ∂μ

theorem restrict_admissible (n : ℕ) (μ : Measure FullEnv) (h : FullAdmissible n μ) :
    Admissible (μ.map (restrictEnv n)) := by
  constructor
  · intro a
    let A : ℕ→ℤ := fun s => if hs : s<n then a ⟨s,hs⟩ else 0
    have H : envShift a ∘ restrictEnv n = restrictEnv n ∘ fullShift A := by
      funext W s i; simp [envShift,restrictEnv,fullShift,A,s.isLt]
    rw [Measure.map_map (shift_measurable a) (restrict_measurable n),H,
      ← Measure.map_map (restrict_measurable n) (fullShift_measurable A),h.1]
  · rw [lintegral_map (zeroEnergy_measurable n) (restrict_measurable n)]
    exact h.2

theorem extend_admissible (n : ℕ) (μ : Measure (Env n)) (h : Admissible μ) :
    FullAdmissible n (μ.map (extendEnv n)) := by
  constructor
  · intro A
    let a : Increments n := fun s => A s.val
    have He : fullShift A ∘ extendEnv n=extendEnv n ∘ envShift a := by
      funext W s i
      by_cases hs : s<n <;> simp [fullShift,extendEnv,envShift,a,hs]
    rw [Measure.map_map (fullShift_measurable A) (extend_measurable n),He,
      ← Measure.map_map (extend_measurable n) (shift_measurable a),h.1]
  · have hm : Measurable (fun W : FullEnv => ∏ s : Fin n,(W s.val 0:ℝ≥0∞)) :=
      (zeroEnergy_measurable n).comp (restrict_measurable n)
    rw [lintegral_map hm (extend_measurable n)]
    simpa [extendEnv] using h.2

/-- Finite horizon laws and full environment laws are exactly equivalent for
    the original comparison: any finite-horizon law extends by unit weights. -/
theorem full_universal_iff (n : ℕ) (p q : Law ℤ) :
    FullUniversal n p q ↔ Universal n p q := by
  constructor
  · intro h μ hμ hAd B
    letI : IsProbabilityMeasure μ := hμ
    have H := h (μ.map (extendEnv n)) (Measure.isProbabilityMeasure_map (extend_measurable n).aemeasurable)
      (extend_admissible n μ hAd) B
    have hp : Measurable (fun W : FullEnv => loss p B (restrictEnv n W)) :=
      (loss_measurable p B).comp (restrict_measurable n)
    have hq : Measurable (fun W : FullEnv => loss q B (restrictEnv n W)) :=
      (loss_measurable q B).comp (restrict_measurable n)
    rw [lintegral_map hp (extend_measurable n),lintegral_map hq (extend_measurable n)] at H
    simpa [restrict_extend] using H
  · intro h μ hμ hAd B
    letI : IsProbabilityMeasure μ := hμ
    have H := h (μ.map (restrictEnv n)) (Measure.isProbabilityMeasure_map (restrict_measurable n).aemeasurable)
      (restrict_admissible n μ hAd) B
    rw [lintegral_map (loss_measurable p B) (restrict_measurable n),
      lintegral_map (loss_measurable q B) (restrict_measurable n)] at H
    exact H

theorem pinned_full_universal (n : ℕ) (p q : Law ℤ) :
    FullUniversal (n+1) p q ↔ ConvolutionOrder p q :=
  (full_universal_iff _ _ _).trans (pinned_criterion n p q).1

theorem pinned_full_refutation (n : ℕ) :
    ∃ p q : Law ℤ, Supported 1 p ∧ Supported 1 q ∧ SymUnimodal p ∧ SymUnimodal q ∧
      MajorizedK 1 p q ∧ ¬FullUniversal (n+1) p q := by
  obtain ⟨p,q,hp,hq,hsp,hsq,hm,hn⟩ := pinned_refutation n
  exact ⟨p,q,hp,hq,hsp,hsq,hm,fun h => hn ((full_universal_iff _ _ _).mp h)⟩

end
end Junk

