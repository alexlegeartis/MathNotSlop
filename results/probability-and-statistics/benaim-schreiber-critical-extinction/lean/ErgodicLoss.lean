import StrictLoss
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter Set Function Matrix Finset
namespace BS
noncomputable section
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
def ErgodicOn (μ : Measure Ω) (T : Ω ≃ᵐ Ω) : Prop :=
  ∀ s : Set Ω,MeasurableSet s→(∀ᵐω ∂μ,T ω∈s↔ω∈s)→μ s=0 ∨ μ s=1
def dsum (T : Ω→Ω) (d : Ω→ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j∈range n,d (T^[j] ω)
/-- Standard pointwise Birkhoff ergodic theorem, a precise typed external
theorem on integrable real observables of an ergodic probability system.
No assertion about the population process occurs in this premise. -/
def BirkhoffInput (μ : Measure Ω) (T : Ω ≃ᵐ Ω) : Prop :=
  MeasurePreserving T μ μ→ErgodicOn μ T→
  ∀ d : Ω→ℝ,Measurable d→Integrable d μ→
    ∀ᵐ ω ∂μ,Tendsto (fun n : ℕ=>dsum T d n ω/(n:ℝ)) atTop (𝓝 (∫ ω,d ω ∂μ))
theorem iter_loss (T : Ω→Ω) (M r d : Ω→ℝ) (ω : Ω)
    (h : ∀ j : ℕ, 0<r (T^[j] ω) ∧ M (T (T^[j] ω))≤r (T^[j] ω)*M (T^[j] ω)*Real.exp (-d (T^[j] ω)))
    (n : ℕ) : M (T^[n] ω)≤M ω*rprod T r n ω*Real.exp (-dsum T d n ω) := by
  induction n with
  | zero=>simp [rprod,dsum]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hpos : 0≤r (T^[n] ω)*Real.exp (-d (T^[n] ω)) :=
      mul_nonneg (h n).1.le (Real.exp_pos _).le
    calc
      _ ≤ M (T^[n] ω)*(r (T^[n] ω)*Real.exp (-d (T^[n] ω))) := by linarith only [(h n).2]
      _ ≤ (M ω*rprod T r n ω*Real.exp (-dsum T d n ω))*
        (r (T^[n] ω)*Real.exp (-d (T^[n] ω))) := mul_le_mul_of_nonneg_right ih hpos
      _ = M ω*rprod T r (n+1) ω*Real.exp (-dsum T d (n+1) ω) := by
        have hp : rprod T r (n+1) ω=rprod T r n ω*r (T^[n] ω) := Finset.prod_range_succ _ _
        have hs : dsum T d (n+1) ω=dsum T d n ω+d (T^[n] ω) := Finset.sum_range_succ _ _
        rw [hp,hs,neg_add,Real.exp_add]
        ring
/-- The exponentially decaying upper bound follows from the actual
critical linear product growth and positive ergodic loss. -/
theorem path_decay (T : Ω→Ω) (M r d : Ω→ℝ) (B : Ω→Mat ι) (ω : Ω)
    (h : ∀ j : ℕ, 0≤M (T^[j] ω) ∧ 0<r (T^[j] ω) ∧
      M (T (T^[j] ω))≤r (T^[j] ω)*M (T^[j] ω)*Real.exp (-d (T^[j] ω)))
    (hlin : ∀ n,rprod T r n ω≤matrixMass (linProd T B n ω))
    (hcrit : Tendsto (fun n : ℕ=>Real.log (matrixMass (linProd T B n ω))/(n:ℝ)) atTop (𝓝 0))
    (c : ℝ) (hc : 0<c)
    (havg : Tendsto (fun n : ℕ=>dsum T d n ω/(n:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ=>M (T^[n] ω)) atTop (𝓝 0) := by
  have hM0 : 0≤M ω := by simpa using (h 0).1
  have hn : ∀n,0<matrixMass (linProd T B n ω) := by
    intro n
    exact (show 0<rprod T r n ω from prod_pos fun j _=>(h j).2.1).trans_le (hlin n)
  have hh : ∀n,M (T^[n] ω)≤M ω*Real.exp (Real.log (matrixMass (linProd T B n ω))-dsum T d n ω) := by
    intro n
    have H := iter_loss T M r d ω (fun j=>(h j).2) n
    have H' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlin n) hM0)
      (Real.exp_pos (-dsum T d n ω)).le
    calc
      _ ≤ M ω*matrixMass (linProd T B n ω)*Real.exp (-dsum T d n ω) := H.trans H'
      _ = _ := by rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (hn n),mul_assoc]
  have hconv := hcrit.sub havg
  simp only [zero_sub] at hconv
  have hneg : ∀ᶠ n : ℕ in atTop,
      Real.log (matrixMass (linProd T B n ω))/(n:ℝ)-dsum T d n ω/(n:ℝ)< -c/2 :=
    (tendsto_order.1 hconv).2 _ (by linarith)
  have hbound : ∀ᶠ n : ℕ in atTop,
      M (T^[n] ω)≤M ω*Real.exp ((-c/2)*(n:ℝ)) := by
    filter_upwards [hneg,eventually_ge_atTop (1:ℕ)] with n hneg hn1
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hdiv : (Real.log (matrixMass (linProd T B n ω))-dsum T d n ω)/(n:ℝ)< -c/2 := by
      rw [sub_div]; exact hneg
    have hArg := (div_lt_iff₀ hn0).1 hdiv
    exact (hh n).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hArg.le) hM0)
  have hAt : Tendsto (fun n : ℕ => (-c/2)*(n:ℝ)) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (by linarith : -c/2<0)).2 tendsto_natCast_atTop_atTop
  have hlim := tendsto_const_nhds (x:=M ω) (f:=atTop).mul (Real.tendsto_exp_atBot.comp hAt)
  simp only [mul_zero] at hlim
  exact squeeze_zero' (Eventually.of_forall fun n=>(h n).1) hbound hlim

/-- For a measure-preserving transformation, if the translates of a
measurable observable converge a.s. to zero, that observable is zero a.e.
The proof uses equality of laws and uniqueness of convergence in measure,
not any integrability of the observable. -/
theorem stationary_zero (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω ≃ᵐ Ω)
    (hT : MeasurePreserving T μ μ) (M : Ω→ℝ) (hM : Measurable M)
    (ht : ∀ᵐω ∂μ,Tendsto (fun n : ℕ=>M (T^[n] ω)) atTop (𝓝 0)) :
    M=ᵐ[μ] 0 := by
  have hmeas : ∀n : ℕ,Measurable (fun ω=>M (T^[n] ω)) := fun n=>hM.comp (hT.iterate n).measurable
  have hconv : TendstoInMeasure μ (fun n : ℕ=>fun ω=>M (T^[n] ω)) atTop (fun _=>0) :=
    tendstoInMeasure_of_tendsto_ae (fun n=>(hmeas n).aestronglyMeasurable) ht
  have hc : TendstoInMeasure μ (fun _ : ℕ=>M) atTop (fun _=>0) := by
    intro ε hε
    have hh := hconv ε hε
    let s : Set Ω := {ω|ε≤edist (M ω) 0}
    have hs : MeasurableSet s := measurableSet_le measurable_const (hM.edist measurable_const)
    have he : ∀ n : ℕ, μ {ω|ε≤edist (M (T^[n] ω)) 0}=μ s := fun n=>(hT.iterate n).measure_preimage hs.nullMeasurableSet
    change Tendsto (fun _ : ℕ=>μ s) atTop (𝓝 0)
    conv at hh => congr; ext n; rw [he n]
    exact hh
  have hc' : TendstoInMeasure μ (fun _ : ℕ=>M) atTop M :=
    tendstoInMeasure_of_tendsto_ae (fun _=>hM.aestronglyMeasurable) (Eventually.of_forall fun _=>tendsto_const_nhds)
  exact tendstoInMeasure_ae_unique hc' hc
/-- The nonlinear strict-loss / ergodicity contradiction. This proves the
novel stochastic step using only the typed ordinary Birkhoff theorem. -/
theorem ergodic_strict_loss_zero (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω ≃ᵐ Ω)
    (hT : MeasurePreserving T μ μ) (hE : ErgodicOn μ T) (hBirk : BirkhoffInput μ T)
    (M r d : Ω→ℝ) (B : Ω→Mat ι) (hM : Measurable M) (hd : Measurable d)
    (hd01 : ∀ω,0≤d ω ∧ d ω≤1) (hB : ∀ω,MNN (B ω))
    (w : Ω→Vec ι) (hw : Dual μ T B w r) (hcrit : critGrowth μ T B)
    (hstep : ∀ᵐω ∂μ,0≤M ω ∧ (0<M ω→0<d ω) ∧ M (T ω)≤r ω*M ω*Real.exp (-d ω)) :
    M=ᵐ[μ] 0 := by
  by_contra hn
  have hdint : Integrable d μ := Integrable.of_bound hd.aestronglyMeasurable 1
    (Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (hd01 ω).1]; exact (hd01 ω).2)
  have hmean : 0<∫ω,d ω ∂μ := by
    apply lt_of_le_of_ne (integral_nonneg (fun ω=>(hd01 ω).1))
    intro he
    have hδ0 := (integral_eq_zero_iff_of_nonneg (fun ω=>(hd01 ω).1) hdint).1 he.symm
    apply hn
    filter_upwards [hδ0,hstep] with ω h0 hs
    change d ω=0 at h0
    change M ω=0
    by_contra hm
    have hp : 0<M ω := lt_of_le_of_ne hs.1 (fun ee=>hm ee.symm)
    have hh := hs.2.1 hp
    rw [h0] at hh
    exact lt_irrefl _ hh
  have havg := hBirk hT hE d hd hdint
  have hstepAll := ae_iterates T hT hstep
  have hwAll := ae_iterates T hT hw.2.2
  have hdecay : ∀ᵐω ∂μ,Tendsto (fun n : ℕ=>M (T^[n] ω)) atTop (𝓝 0) := by
    filter_upwards [havg,hstepAll,hwAll,hcrit] with ω ha hs hv hc
    have hpath : ∀ j : ℕ,0≤M (T^[j] ω) ∧ 0<r (T^[j] ω) ∧
        M (T (T^[j] ω))≤r (T^[j] ω)*M (T^[j] ω)*Real.exp (-d (T^[j] ω)) :=
      fun j=>⟨(hs j).1,(hv j).2.2.1,(hs j).2.2⟩
    have hcov : ∀j : ℕ,(B (T^[j] ω)).transpose *ᵥ w (T (T^[j] ω))=r (T^[j] ω) • w (T^[j] ω) :=
      fun j=>(hv j).2.2.2
    have hsimplex : ∀j : ℕ,simplex (w (T^[j] ω)) := fun j=>⟨pp_nn (hv j).1,(hv j).2.1⟩
    exact path_decay T M r d B ω hpath (dual_prod_bound T B w r hB ω hcov hsimplex) hc _ hmean ha
  exact hn (stationary_zero μ T hT M hM hdecay)
end
end BS
