import Assumptions
open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter Set Function Matrix Finset
namespace BS
noncomputable section
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
/-- Actual equality in laws transfers pullback almost-sure convergence to
forward convergence in probability; never asserts forward a.s. extinction. -/
theorem pullback_to_forward (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω ≃ᵐ Ω)
    (hT : MeasurePreserving T μ μ) (A : Ω→Vec ι→Mat ι) (hm : BorelMat A) (x : Vec ι)
    (h : ∀ᵐ ω ∂μ,Tendsto (fun n=>pull T A x n ω) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n : ℕ=>fun ω=>traj T A n ω x) atTop 0 := by
  have hc : TendstoInMeasure μ (fun n : ℕ=>pull T A x n) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun n=>(pull_measurable T A hm x n).aestronglyMeasurable) h
  intro ε he
  have hε := hc ε he
  have heq : ∀n : ℕ,μ {ω|ε≤edist (traj T A n ω x) (0:Vec ι)}=
      μ {ω|ε≤edist (pull T A x n ω) (0:Vec ι)} := by
    intro n
    let s : Set Ω := {ω|ε≤edist (pull T A x n ω) (0:Vec ι)}
    have hs : MeasurableSet s := measurableSet_le measurable_const ((pull_measurable T A hm x n).edist measurable_const)
    have hpre : (T^[n]) ⁻¹' s={ω|ε≤edist (traj T A n ω x) (0:Vec ι)} := by
      ext ω; simp [s,Set.mem_preimage,pull_forward]
    rw [← hpre]
    exact (hT.iterate n).measure_preimage hs.nullMeasurableSet
  convert hε using 1
  funext n
  exact heq n

/-- Full positive conclusion under the source boundedness and normalized
linear dual direction. The latter is constructed by dual_from_EP, using
the exact earlier stochastic Perron theorem. No A6 is used. -/
theorem critical_bounded_extinction (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω ≃ᵐ Ω)
    (hT : MeasurePreserving T μ μ) (hE : ErgodicOn μ T)
    (A : Ω→Vec ι→Mat ι) (hA : ∀ω x,NN x→MNN (A ω x))
    (hm : BorelMat A) (hf : ∀ω,ContinuousOn (pop A ω) (cone (ι:=ι)))
    (hprim : A3 μ T A) (hc : A5 A) (hcrit : critGrowth μ T (fun ω=>A ω 0))
    (hEP : EPInput (ι:=ι) μ T.symm) (hBirk : BirkhoffInput μ T)
    (x : Vec ι) (hx : NN x) (hb : ∀ᵐω ∂μ,∃R:ℝ,∀n,‖pull T A x n ω‖≤R) :
    (∀ᵐω ∂μ,Tendsto (fun n=>pull T A x n ω) atTop (𝓝 0)) ∧
    TendstoInMeasure μ (fun n : ℕ=>fun ω=>traj T A n ω x) atTop 0 := by
  let B : Ω→Mat ι := fun ω=>A ω 0
  have hB : ∀ω,MNN (B ω) := fun ω=>hA ω 0 nn_zero
  have hBm : Measurable B := zero_linear_measurable A hm
  obtain ⟨w,r,hwr⟩ := dual_from_EP μ T hT B hB hBm (A3_linear μ T A hprim) hEP
  let M := maxM T A x w
  have hM : Measurable M := maxM_measurable T A hm x w hwr.1
  let d : Ω→ℝ := fun ω=>loss (r ω) (M ω) (M (T ω))
  have hd : Measurable d := loss_measurable r M (M∘T) hwr.2.1 hM (hM.comp T.measurable)
  have hd01 : ∀ω,0≤d ω ∧ d ω≤1 := fun ω=>loss_bounds _ _ _
  have hpos := pull_omega_positive μ T hT A x hx hA hf hprim hb
  have hstep : ∀ᵐω ∂μ,0≤M ω ∧ (0<M ω→0<d ω) ∧ M (T ω)≤r ω*M ω*Real.exp (-d ω) := by
    filter_upwards [hwr.2.2,hT.quasiMeasurePreserving.ae hwr.2.2,hb,hT.quasiMeasurePreserving.ae hb,hpos]
      with ω hw hwt hbw hbwt hpw
    have H := maxM_step T A x hx hA hf hc w r ω hw.1 hwt.1 hw.2.2.1 hw.2.2.2 hbw hbwt hpw
    obtain ⟨h0,h1,h2,h3⟩ := H
    have hl := loss_step (r ω) (M ω) (M (T ω)) hw.2.2.1 h0 h1 h2 h3
    exact ⟨h0,hl⟩
  have hzero := ergodic_strict_loss_zero μ T hT hE hBirk M r d B hM hd hd01 hB w hwr hcrit hstep
  have hpull : ∀ᵐω ∂μ,Tendsto (fun n=>pull T A x n ω) atTop (𝓝 0) := by
    filter_upwards [hzero,hb,hwr.2.2] with ω h0 hbω hw
    exact Mval_zero_tendsto (fun n=>pull T A x n ω) (w ω) hw.1
      (fun n=>traj_nn T A hA n _ _ hx) hbω h0
  exact ⟨hpull,pullback_to_forward μ T hT A hm x hpull⟩
/-- Original full A1–A5 critical case for every deterministic x≥0.
Three precisely cited general known external theorem interfaces (source
Proposition4, Evstigneev–Pirogov, ordinary Birkhoff) are explicit typed
hypotheses; all new probabilistic and nonlinear implications are proved. -/
theorem critical_extinction (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω ≃ᵐ Ω)
    (hT : MeasurePreserving T μ μ) (hE : ErgodicOn μ T)
    (A : Ω→Vec ι→Mat ι) (hA : ∀ω x,NN x→MNN (A ω x))
    (h2 : A2 μ A) (h3 : A3 μ T A) (h4 : A4 μ A) (h5 : A5 A)
    (hcrit : critGrowth μ T (fun ω=>A ω 0))
    (hP4 : Prop4Input (ι:=ι) μ T) (hEP : EPInput (ι:=ι) μ T.symm) (hBirk : BirkhoffInput μ T) :
    ∀ x,NN x→(∀ᵐω ∂μ,Tendsto (fun n=>pull T A x n ω) atTop (𝓝 0)) ∧
      TendstoInMeasure μ (fun n : ℕ=>fun ω=>traj T A n ω x) atTop 0 := by
  intro x hx
  obtain ⟨hm,hf⟩ := A4_basic μ A h4
  exact critical_bounded_extinction μ T hT hE A hA hm hf h3 h5 hcrit hEP hBirk x hx (hP4 hT hE A hA h2 x hx)
end
end BS
