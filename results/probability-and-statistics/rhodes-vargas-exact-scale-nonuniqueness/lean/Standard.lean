import Symmetries
import ZeroAtom
import Mathlib.MeasureTheory.Constructions.Polish.Basic
open MeasureTheory Set
open scoped ENNReal NNReal
set_option maxHeartbeats 800000
namespace RV
noncomputable section

/-- Kallenberg's standard Borel theorem for locally finite Radon measures.
The measurable structure on RM is the evaluation sigma-field. -/
structure RadonStandard : Prop where
  line : StandardBorelSpace R1
  plane : StandardBorelSpace R2

lemma ortho_meas : MeasurableSet {q:Plane×Plane | ortho q} := by
  have h1:MeasurableSet {q:Plane×Plane | sq q.1=1} :=
    measurableSet_eq_fun (by unfold sq; fun_prop : Measurable (fun q:Plane×Plane=>sq q.1)) measurable_const
  have h2:MeasurableSet {q:Plane×Plane | sq q.2=1} :=
    measurableSet_eq_fun (by unfold sq; fun_prop : Measurable (fun q:Plane×Plane=>sq q.2)) measurable_const
  have h3:MeasurableSet {q:Plane×Plane | dot q.1 q.2=0} :=
    measurableSet_eq_fun (by unfold dot; fun_prop : Measurable (fun q:Plane×Plane=>dot q.1 q.2)) measurable_const
  have h4:MeasurableSet {q:Plane×Plane | q.1.1^2+q.2.1^2=1} :=
    measurableSet_eq_fun (by fun_prop : Measurable (fun q:Plane×Plane=>q.1.1^2+q.2.1^2)) measurable_const
  have h5:MeasurableSet {q:Plane×Plane | q.1.2^2+q.2.2^2=1} :=
    measurableSet_eq_fun (by fun_prop : Measurable (fun q:Plane×Plane=>q.1.2^2+q.2.2^2)) measurable_const
  have h6:MeasurableSet {q:Plane×Plane | q.1.1*q.1.2+q.2.1*q.2.2=0} :=
    measurableSet_eq_fun (by fun_prop : Measurable (fun q:Plane×Plane=>q.1.1*q.1.2+q.2.1*q.2.2)) measurable_const
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
instance : StandardBorelSpace O := ortho_meas.standardBorel

/-- Equal-law coupling from regular conditional probabilities on standard
Borel spaces (Kallenberg, 2nd ed., Theorem 6.10). The conclusion is general,
not a premise about the special chaos or our separation. -/
def CouplingTheorem : Prop :=
  ∀ (A C E:Type) [MeasurableSpace A] [MeasurableSpace C] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace C] [StandardBorelSpace E]
    (P:Measure A) (Q:Measure C) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f:A→E) (g:C→E), Measurable f → Measurable g → GlueInput P Q f g

abbrev Latent := ℝ≥0 × (O×(R1×R1))
def observe (x:Latent):R2 := RM.smul x.1 (locFun x.2)
def scaledObs (x:ℝ≥0×R2):R2 := RM.smul x.1 (cut2 x.2)
lemma observe_meas:Measurable observe :=
  RM.scale_meas.comp (measurable_fst.prodMk (locFun_meas.comp measurable_snd))
lemma scaledObs_meas:Measurable scaledObs :=
  RM.scale_meas.comp (measurable_fst.prodMk (cut2_meas.comp measurable_snd))

def latentLaw (H:HaarLaw) {v w:ℝ} (P:OneLaw v) (Q:OneLaw w) (D:Measure ℝ≥0) : Measure Latent :=
  D.prod (H.law.prod (P.law.prod Q.law))
instance (H:HaarLaw) {v w:ℝ} (P:OneLaw v) (Q:OneLaw w) (D:Measure ℝ≥0)
    [IsProbabilityMeasure D] : IsProbabilityMeasure (latentLaw H P Q D) := inferInstanceAs
      (IsProbabilityMeasure (D.prod (H.law.prod (P.law.prod Q.law))))

lemma observe_law (H:HaarLaw) {v w:ℝ} (P:OneLaw v) (Q:OneLaw w) (D:Measure ℝ≥0)
    [IsProbabilityMeasure D] :
    (latentLaw H P Q D).map observe=(D.prod (mixed H P Q)).map scaledObs := by
  rw [mixed,←Measure.map_id (μ:=D),←Law.pair _ _ measurable_id mixFun_meas,
    Measure.map_map scaledObs_meas (measurable_id.prodMap mixFun_meas)]
  simp only [Measure.map_id]
  rfl

lemma latent_left_good (H:HaarLaw) {v:ℝ} (P:OneLaw v) (D:Measure ℝ≥0)
    [MeasurableSingletonClass R1] [IsProbabilityMeasure D] :
    ∀ᵐ (x:Latent) ∂latentLaw H P lebLaw D,x.2.2.2=vol1 := by
  have h0: ∀ᵐ (x:R1) ∂lebLaw.law,x=vol1 := by
    change ∀ᵐ (x:R1) ∂Measure.dirac vol1,x=vol1
    rw [ae_dirac_eq]
    simp
  have h1 : ∀ᵐ (x:R1×R1) ∂P.law.prod lebLaw.law,True ∧ x.2=vol1 :=
    ae_pair (Filter.Eventually.of_forall fun _=>trivial) h0
  have h2 : ∀ᵐ (x:O×(R1×R1)) ∂H.law.prod (P.law.prod lebLaw.law),True ∧ True ∧ x.2.2=vol1 :=
    ae_pair (Filter.Eventually.of_forall fun _=>trivial) h1
  have h3 : ∀ᵐ (x:Latent) ∂latentLaw H P lebLaw D,True ∧ True ∧ True ∧ x.2.2.2=vol1 :=
    ae_pair (Filter.Eventually.of_forall fun _=>trivial) h2
  exact h3.mono fun _ h=>h.2.2.2

def Good2 (x:Latent):Prop :=
  Carried (x.2.2.1:Measure ℝ) ∧ Full (x.2.2.1:Measure ℝ) ∧
  Carried (x.2.2.2:Measure ℝ) ∧ Full (x.2.2.2:Measure ℝ)
lemma latent_right_good (H:HaarLaw) {v w:ℝ} (P:OneLaw v) (Q:OneLaw w) (D:Measure ℝ≥0)
    [IsProbabilityMeasure D]
    (hP:∀ᵐ (μ:R1) ∂P.law,Carried (μ:Measure ℝ)) (hQ:∀ᵐ (μ:R1) ∂Q.law,Carried (μ:Measure ℝ)) :
    ∀ᵐ (x:Latent) ∂latentLaw H P Q D,Good2 x := by
  have h1:∀ᵐ (x:R1×R1) ∂P.law.prod Q.law,
      (Carried (x.1:Measure ℝ) ∧ Full (x.1:Measure ℝ)) ∧
      (Carried (x.2:Measure ℝ) ∧ Full (x.2:Measure ℝ)) :=
    ae_pair (hP.and P.full) (hQ.and Q.full)
  have h2:∀ᵐ (x:O×(R1×R1)) ∂H.law.prod (P.law.prod Q.law),
      True ∧ (Carried (x.2.1:Measure ℝ) ∧ Full (x.2.1:Measure ℝ)) ∧
      (Carried (x.2.2:Measure ℝ) ∧ Full (x.2.2:Measure ℝ)) :=
    ae_pair (Filter.Eventually.of_forall fun _=>trivial) h1
  have h3 := ae_pair (show ∀ᵐ _ ∂D, True from Filter.Eventually.of_forall fun _=>trivial) h2
  exact h3.mono fun _ h=>⟨h.2.2.1.1,h.2.2.1.2,h.2.2.2.1,h.2.2.2.2⟩

lemma latent_positive (H:HaarLaw) {v w:ℝ} (P:OneLaw v) (Q:OneLaw w) (D:Measure ℝ≥0)
    [IsProbabilityMeasure D] (hD:D {c:ℝ≥0|c≠0}≠0) :
    latentLaw H P Q D {x:Latent|x.1≠0}≠0 := by
  have hS:MeasurableSet {c:ℝ≥0|c≠0}:=(measurableSet_singleton (0:ℝ≥0)).compl
  have h := Measure.map_fst_prod (μ:=D) (ν:=H.law.prod (P.law.prod Q.law))
  rw [measure_univ,one_smul] at h
  rw [←h,Measure.map_apply measurable_fst hS] at hD
  exact hD

/-- Pointwise incompatibility of the actual scaled, restricted measures;
the scalar on the left may even be zero. -/
lemma observations_distinct (x y:Latent) (h:x.2.2.2=vol1) (g:Good2 y) (hy:y.1≠0) :
    observe x ≠ observe y := by
  intro e
  have eu:=congrArg (fun m:R2=>(m:Measure Plane)) e
  change (x.1:ℝ≥0) • localized x.2.1 ((x.2.2.1:Measure ℝ).prod (x.2.2.2:Measure ℝ)) =
    (y.1:ℝ≥0) • localized y.2.1 ((y.2.2.1:Measure ℝ).prod (y.2.2.2:Measure ℝ)) at eu
  rw [h] at eu
  obtain ⟨hν,fν,hη,fη⟩:=g
  exact separated (x.2.2.1:Measure ℝ) (y.2.2.1:Measure ℝ) (y.2.2.2:Measure ℝ)
    hν hη fν fη x.2.1 y.2.1 (x.1:ℝ≥0∞) (y.1:ℝ≥0∞) (ENNReal.coe_ne_zero.mpr hy) eu

/-- The nonuniqueness survives arbitrary independent, finite nonnegative
scalar factors with a nontrivial right-hand factor. -/
theorem mixed_separate (S:RadonStandard) (C:CouplingTheorem) (H:HaarLaw)
    {v w z:ℝ} (P:OneLaw v) (Q:OneLaw w) (R:OneLaw z)
    (hQ:∀ᵐ (μ:R1) ∂Q.law,Carried (μ:Measure ℝ))
    (hR:∀ᵐ (μ:R1) ∂R.law,Carried (μ:Measure ℝ))
    (D E:Measure ℝ≥0) [IsProbabilityMeasure D] [IsProbabilityMeasure E]
    (hE:E {c:ℝ≥0|c≠0}≠0) :
    let _ := S.line
    (D.prod (mixed H P lebLaw)).map scaledObs ≠ (E.prod (mixed H Q R)).map scaledObs := by
  let _ : StandardBorelSpace R1 := S.line
  let _ : StandardBorelSpace R2 := S.plane
  change (D.prod (mixed H P lebLaw)).map scaledObs ≠ _
  rw [←observe_law H P lebLaw D,←observe_law H Q R E]
  have hc : GlueInput (latentLaw H P lebLaw D) (latentLaw H Q R E) observe observe :=
    C Latent Latent R2 _ _ observe observe observe_meas observe_meas
  exact separated_positive_mass hc (latent_left_good H P D) (latent_right_good H Q R E hQ hR)
    ((measurableSet_singleton (0:ℝ≥0)).compl.preimage measurable_fst)
      (latent_positive H Q R E hE) observations_distinct

end
end RV
