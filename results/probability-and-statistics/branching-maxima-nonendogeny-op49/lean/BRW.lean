import RTP
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace Branch.RTP
variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] (P : RTP (Θ:=Θ) μ)
noncomputable section
def disp (γ : ℝ) (θ : Θ) (i : ℕ) : ℝ := P.weight θ i + γ
def above (γ t : ℝ) : Set Ω := {w | t < P.disp γ (P.innov w []) 0}
def moment (γ t : ℝ) : ℝ≥0∞ :=
  ∫⁻ w, ∑' i : ℕ, if P.present (P.innov w []) i then
    ENNReal.ofReal (Real.exp (t * P.disp γ (P.innov w []) i)) else 0 ∂μ
def topCount (γ b : ℝ) : ℝ≥0∞ :=
  ∫⁻ w, ∑' i : ℕ, if P.present (P.innov w []) i = true ∧ P.disp γ (P.innov w []) i = b
    then (1:ℝ≥0∞) else 0 ∂μ
def source (γ : ℝ) : Prop :=
  iIndepFun (fun v : Node => fun w => P.innov w v) μ ∧
  (∀ v : Node, μ.map (fun w => P.innov w v) = μ.map (fun w => P.innov w [])) ∧
  (∀ᵐ w ∂μ, P.present (P.innov w []) 0 = true ∧
    ∀ i j : ℕ, i ≤ j → P.present (P.innov w []) j = true →
      P.present (P.innov w []) i = true ∧
      P.disp γ (P.innov w []) j ≤ P.disp γ (P.innov w []) i) ∧
  ∃ t : ℝ, 0 < t ∧ P.moment γ t < ⊤
def finiteSpeed (γ : ℝ) : Prop :=
  ∃ R : ℕ → Ω → ℝ, ∀ᵐ w ∂μ,
    (∀ n : ℕ, IsLUB {r : ℝ | ∃ v : Depth n, pathLive P.present (P.innov w) [] v.val ∧
       r = pathSum (P.disp γ) (P.innov w) [] v.val} (R n w)) ∧
    Tendsto (fun n : ℕ => R n w / (n:ℝ)) atTop (𝓝 γ)
def topFinite (γ b : ℝ) : Prop :=
  μ (P.above γ b) = 0 ∧ (∀ t < b, 0 < μ (P.above γ t)) ∧ P.topCount γ b < 1
def condition60 (γ : ℝ) : Prop :=
  (∀ t, 0 < μ (P.above γ t)) ∨ ∃ b, P.topFinite γ b
/-- Finite-endpoint implication of Aldous--Bandyopadhyay, Lemma 47.
Only needed when a finite real speed exists. -/
def lemma47 : Prop :=
  ∀ γ b : ℝ, P.source γ → P.finiteSpeed γ → P.topFinite γ b → γ < b
lemma positive_of_speed (prior : P.lemma47) {γ : ℝ}
    (hs : P.source γ) (hf : P.finiteSpeed γ) (hc : P.condition60 γ) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < μ (P.positiveEvent δ) := by
  have e : ∃ t > γ, 0 < μ (P.above γ t) := by
    rcases hc with h|⟨b,h⟩
    · exact ⟨γ+1,by linarith,h _⟩
    obtain ⟨t,ht,hb⟩ := exists_between (prior γ b hs hf h)
    exact ⟨t,ht,h.2.1 t hb⟩
  obtain ⟨t,ht,hp⟩ := e
  refine ⟨t-γ,sub_pos.mpr ht,hp.trans_le (measure_mono_ae ?_)⟩
  filter_upwards [hs.2.2.1] with w hw
  intro h
  change t < P.weight (P.innov w []) 0 + γ at h
  exact ⟨0,hw.1,by linarith⟩
end
end Branch.RTP
