import OneSided
open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter Set Function Matrix Finset
namespace BS
noncomputable section
variable {S ι : Type*} [MeasurableSpace S] [Fintype ι] [DecidableEq ι] [Nonempty ι]
def shiftN (e : ℕ→S) : ℕ→S := fun n=>e (n+1)
def shiftZ : (ℤ→S) ≃ᵐ (ℤ→S) where
  toFun e := fun n=>e (n+1)
  invFun e := fun n=>e (n-1)
  left_inv e := by funext n; simp
  right_inv e := by funext n; simp
  measurable_toFun := measurable_pi_lambda _ (fun n=>measurable_pi_apply (n+1))
  measurable_invFun := measurable_pi_lambda _ (fun n=>measurable_pi_apply (n-1))
def restrictN (e : ℤ→S) : ℕ→S := fun n=>e n
def headN (e : ℕ→S) : S := e 0
def headZ (e : ℤ→S) : S := e 0
theorem shiftN_measurable : Measurable (shiftN (S:=S)) :=
  measurable_pi_lambda _ (fun n=>measurable_pi_apply (n+1))
theorem restrictN_measurable : Measurable (restrictN (S:=S)) :=
  measurable_pi_lambda _ (fun n=>measurable_pi_apply (n:ℤ))
theorem restrictN_comm (e : ℤ→S) : restrictN (shiftZ e)=shiftN (restrictN e) := by
  funext n
  change e ((n:ℤ)+1)=e ((n+1:ℕ):ℤ)
  simp
theorem headN_measurable : Measurable (headN (S:=S)) := measurable_pi_apply 0
theorem headZ_measurable : Measurable (headZ (S:=S)) := measurable_pi_apply 0
theorem head_comm (e : ℤ→S) : headN (restrictN e)=headZ e := rfl
def envA₁ (A : S→Vec ι→Mat ι) := liftA headN A
def envA₂ (A : S→Vec ι→Mat ι) := liftA headZ A
theorem envA_comm (A : S→Vec ι→Mat ι) : liftA restrictN (envA₁ A)=envA₂ A := rfl

/-- Classical canonical natural extension of an ergodic stationary sequence
on a standard Borel state space (Kolmogorov consistency and Rokhlin);
exactly the construction invoked by Benaïm–Schreiber, Appendix B pp29–30.
This premise is purely about probability measures and shifts, and contains
no population hypothesis or extinction conclusion. -/
def NaturalExtensionInput [StandardBorelSpace S] (ν : Measure (ℕ→S)) : Prop :=
  IsProbabilityMeasure ν→MeasurePreserving shiftN ν ν→ErgodicMap ν shiftN→
  ∃ μ : Measure (ℤ→S),IsProbabilityMeasure μ ∧
    MeasurePreserving shiftZ μ μ ∧ ErgodicOn μ shiftZ ∧ MeasurePreserving restrictN μ ν

/-- Full original one-sided stationary ergodic process, with genuine
environment E_n=e(n), marginal A2 and A4, actual trajectory A3, actual A5,
critical linearized growth, every deterministic x≥0; simultaneous a.s.
pullback on a stationary two-sided extension and forward in probability
under the given one-sided law. Four named exact classical input theorems
are explicit; none assumes a note-specific lemma. -/
theorem critical_stationary_process [StandardBorelSpace S] (ν : Measure (ℕ→S)) [IsProbabilityMeasure ν]
    (hN : MeasurePreserving shiftN ν ν) (hEn : ErgodicMap ν shiftN) (A : S→Vec ι→Mat ι)
    (hA : ∀e x,NN x→MNN (A e x))
    (h2 : A2 (Measure.map headN ν) A) (h3 : A3Map ν shiftN (envA₁ A))
    (h4 : A4 (Measure.map headN ν) A) (h5 : A5 A)
    (hcrit : critGrowthMap ν shiftN (fun e=>envA₁ A e 0))
    (hExt : NaturalExtensionInput ν)
    (hP4 : ∀ μ : Measure (ℤ→S),IsProbabilityMeasure μ→Prop4Input (ι:=ι) μ shiftZ)
    (hEP : ∀ μ : Measure (ℤ→S),IsProbabilityMeasure μ→MeasurePreserving shiftZ μ μ→EPInput (ι:=ι) μ (shiftZ (S:=S)).symm)
    (hBirk : ∀ μ : Measure (ℤ→S),IsProbabilityMeasure μ→BirkhoffInput μ shiftZ) :
    ∃ μ : Measure (ℤ→S),IsProbabilityMeasure μ ∧
      MeasurePreserving shiftZ μ μ ∧ ErgodicOn μ shiftZ ∧ MeasurePreserving restrictN μ ν ∧
      ∀x,NN x→(∀ᵐ e ∂μ,Tendsto (fun n=>pull shiftZ (envA₂ A) x n e) atTop (𝓝 0)) ∧
        TendstoInMeasure ν (fun n : ℕ=>fun e=>traj shiftN (envA₁ A) n e x) atTop 0 := by
  obtain ⟨μ,hμ,hT,hE,hp⟩ := hExt inferInstance hN hEn
  letI : IsProbabilityMeasure μ := hμ
  have hh : MeasurePreserving headN ν (Measure.map headN ν) := ⟨headN_measurable,rfl⟩
  have h2' : A2 ν (envA₁ A) := A2_factor ν _ headN hh A h2
  obtain ⟨hm,hf⟩ := A4_basic _ A h4
  have hm' : BorelMat (envA₁ A) := Borel_factor headN headN_measurable A hm
  have hf' : ∀e,ContinuousOn (pop (envA₁ A) e) (cone (ι:=ι)) := fun e=>hf (headN e)
  have hc' : A5 (envA₁ A) := A5_factor headN A h5
  refine ⟨μ,hμ,hT,hE,hp,?_⟩
  simpa only [envA_comm] using critical_factor μ ν shiftZ shiftN shiftN_measurable restrictN hp restrictN_comm hT hE
    (envA₁ A) (fun e=>hA (headN e)) h2' h3 hm' hf' hc' hcrit (hP4 μ hμ) (hEP μ hμ hT) (hBirk μ hμ)
end
end BS
