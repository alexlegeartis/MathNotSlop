import CumContinuity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace Larch
noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Filter Topology
set_option maxHeartbeats 180000
def moment (μ : Measure Ω) (f : Ω→ℝ) (q : ℝ) : ℝ≥0∞ := ∫⁻ x,‖f x‖ₑ ^ q ∂μ
lemma norm_eq_moment {μ : Measure Ω} (f : Ω→ℝ) (p : ℝ≥0∞) (hp0 : p≠0) (hpt : p≠⊤) :
    eLpNorm f p μ = (moment μ f p.toReal)^(1/p.toReal) :=
  eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt
lemma moment_eq_norm_pow {μ : Measure Ω} (f : Ω→ℝ) (p : ℝ≥0∞) (hp0 : p≠0) (hpt : p≠⊤) :
    moment μ f p.toReal=(eLpNorm f p μ)^p.toReal := by
  rw [norm_eq_moment f p hp0 hpt,← ENNReal.rpow_mul,one_div_mul_cancel (ENNReal.toReal_pos hp0 hpt).ne']
  simp
lemma moment_cauchy {μ : Measure Ω} {f : Ω→ℝ} (hf : AEStronglyMeasurable f μ)
    {q r : ℝ} (hq : 0≤q) (hr : 0≤r) :
    moment μ f (q+r) ≤ (moment μ f (q*2))^(1/2:ℝ)*(moment μ f (r*2))^(1/2:ℝ) := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f:=fun x=>‖f x‖ₑ^q) (g:=fun x=>‖f x‖ₑ^r)
    (hf.enorm.pow_const q) (hf.enorm.pow_const r)
  simpa only [moment,Pi.mul_apply,← ENNReal.rpow_add_of_nonneg q r hq hr,← ENNReal.rpow_mul] using H

lemma moment6 {μ : Measure Ω} {f : Ω→ℝ} (hf : AEStronglyMeasurable f μ) :
    moment μ f 6≤(moment μ f 2)^(1/2:ℝ)*(moment μ f 10)^(1/2:ℝ) := by
  convert moment_cauchy hf (q:=1) (r:=5) (by norm_num) (by norm_num) using 1 <;> norm_num
lemma moment8 {μ : Measure Ω} {f : Ω→ℝ} (hf : AEStronglyMeasurable f μ) :
    moment μ f 8≤(moment μ f 6)^(1/2:ℝ)*(moment μ f 10)^(1/2:ℝ) := by
  convert moment_cauchy hf (q:=3) (r:=5) (by norm_num) (by norm_num) using 1 <;> norm_num

/-- Uniform L10 and L2 convergence entail L8 convergence, by the Fatou bound in
measure and two explicit Cauchy–Schwarz moment interpolations. -/
theorem lp_upgrade : LpUpgrade := by
  intro μ hμ X Z hX hZ hB h
  letI : IsProbabilityMeasure μ := hμ
  obtain ⟨B,hBt,hB⟩ := hB
  have hm : TendstoInMeasure μ X atTop Z := tendstoInMeasure_of_tendsto_eLpNorm
    (p:=2) (by norm_num) (fun n=>(hX n).aestronglyMeasurable) hZ.aestronglyMeasurable h
  have hZB : eLpNorm Z 10 μ≤B := eLpNorm_le_of_tendstoInMeasure
    (Eventually.of_forall hB) hm (fun n=>(hX n).aestronglyMeasurable)
  have hZ10 : MemLp Z 10 μ := ⟨hZ.aestronglyMeasurable,hZB.trans_lt hBt⟩
  refine ⟨hZ10.mono_exponent (by norm_num),fun n=>(hX n).mono_exponent (by norm_num),?_⟩
  let f (n : ℕ) := fun x=>X n x-Z x
  have hf (n : ℕ) : MemLp (f n) 10 μ := (hX n).sub hZ10
  have Hnorm (n : ℕ) : eLpNorm (f n) 10 μ≤B+B := by
    have H := eLpNorm_add_le (hX n).aestronglyMeasurable hZ10.neg.aestronglyMeasurable (p:=10) (by norm_num)
    change eLpNorm (X n-Z) 10 μ≤B+B
    rw [sub_eq_add_neg]
    exact H.trans (add_le_add (hB n) (by simpa using hZB))
  let C := (B+B)^(10:ℝ)
  have hCt : C≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.add_lt_top.2 ⟨hBt,hBt⟩).ne
  have H10 (n : ℕ) : moment μ (f n) 10≤C := by
    have H := moment_eq_norm_pow (μ:=μ) (f n) 10 (by norm_num) (by norm_num)
    norm_num at H
    rw [H]
    simpa [C] using ENNReal.rpow_le_rpow (Hnorm n) (by norm_num : (0:ℝ)≤10)
  have H2 : Tendsto (fun n=>moment μ (f n) 2) atTop (𝓝 0) := by
    have H : Tendsto (fun n=>eLpNorm (f n) 2 μ) atTop (𝓝 0) := h
    have HI := H.ennrpow_const 2
    have HE (n : ℕ) : moment μ (f n) 2=(eLpNorm (f n) 2 μ)^(2:ℝ) := by
      simpa using moment_eq_norm_pow (μ:=μ) (f n) 2 (by norm_num) (by norm_num)
    simpa only [HE,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<2)] using HI
  let D := C^(1/2:ℝ)
  have hDt : D≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hCt
  have Hbound : ∀ q : ℝ,
      Tendsto (fun n=>moment μ (f n) q) atTop (𝓝 0) →
      Tendsto (fun n=>(moment μ (f n) q)^(1/2:ℝ)*D) atTop (𝓝 0) := by
    intro q H
    have H' := H.ennrpow_const (1/2:ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<1/2)] at H'
    simpa using ENNReal.Tendsto.mul_const H' (Or.inr hDt)
  have H6 : Tendsto (fun n=>moment μ (f n) 6) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (Hbound 2 H2) (fun n=>zero_le)
    intro n
    exact (moment6 (hf n).aestronglyMeasurable).trans (by dsimp [D]; gcongr; exact H10 n)
  have H8 : Tendsto (fun n=>moment μ (f n) 8) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (Hbound 6 H6) (fun n=>zero_le)
    intro n
    exact (moment8 (hf n).aestronglyMeasurable).trans (by dsimp [D]; gcongr; exact H10 n)
  unfold convergesLp
  have H8' := H8.ennrpow_const (1/8:ℝ)
  have HE (n : ℕ) : eLpNorm (f n) 8 μ=(moment μ (f n) 8)^(1/8:ℝ) := by
    simpa using norm_eq_moment (μ:=μ) (f n) 8 (by norm_num) (by norm_num)
  change Tendsto (fun n=>eLpNorm (f n) 8 μ) atTop (𝓝 0)
  simpa only [HE,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<1/8)] using H8'

end
end Larch
#print axioms Larch.lp_upgrade
