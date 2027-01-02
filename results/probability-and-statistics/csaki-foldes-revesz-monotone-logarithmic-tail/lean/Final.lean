import PathLimit
import HarmonicLimit
open MeasureTheory ProbabilityTheory Set Filter Topology Real Asymptotics
open scoped ENNReal NNReal
noncomputable section
namespace CFR
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable (X:ℕ→Ω→ℝ) (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
variable (hl:∀ i,μ.map (X i)=gaussianReal 0 1)
lemma density_bound (x:ℝ) : gaussianPDFReal 0 1 x≤c := by
  simp only [gaussianPDFReal,c,NNReal.coe_one,mul_one,sub_zero]
  have H := Real.exp_le_one_iff.mpr (show -(x^2)/2≤0 by exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num))
  simpa using mul_le_mul_of_nonneg_left H (show 0≤(Real.sqrt (2*Real.pi))⁻¹ by positivity)
include hm hl in
lemma gaussian_moment3 (i:ℕ) : MemLp (X i) 3 μ := by
  have H : MemLp id 3 (μ.map (X i)) := by rw [hl i]; exact memLp_id_gaussianReal 3
  exact H.comp_of_map (hm i).aemeasurable
include hm hl in
lemma gaussian_center (i:ℕ) : ∫ ω,X i ω ∂μ =0 := by
  change (∫ ω,id (X i ω) ∂μ) = 0
  rw [←integral_map (hm i).aemeasurable (by fun_prop : AEStronglyMeasurable id (μ.map (X i))),hl i]
  exact integral_id_gaussianReal
lemma average_literal (k:ℕ) (ω:Ω) :
    average (μ:=μ) X k ω =
    (∑ i∈Finset.Icc 1 k,(if Blocks.a i<S X i ω then (1:ℝ) else 0)/((i:ℝ)*p (μ:=μ) X i))/Real.log (k:ℝ) := by
  have E : Finset.Icc 1 k = Finset.Ico 1 (k+1) := by ext i; simp
  rw [average,T,E,Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [w,Nat.add_comm]
  split_ifs <;> simp
include hm hi hl
lemma prob_cross :
    μ {ω | ∃ᶠ k in atTop, Blocks.a k<S X k ω}=1 := by
  have E : {ω|∃ᶠ k in atTop,Blocks.a k<S X k ω}=ᵐ[μ] (univ:Set Ω) := by
    filter_upwards [ae_cross X hm hi hl] with ω h
    change (∃ᶠ k in atTop, Blocks.a k<S X k ω) = True
    exact propext (iff_true_intro h)
  rw [measure_congr E,measure_univ]
lemma mean_average :
    Tendsto (fun n=>∫ ω,average (μ:=μ) X n ω ∂μ) atTop (𝓝 1) := by
  have E (n:ℕ) : (∫ ω,average (μ:=μ) X n ω ∂μ)=
      (∑ i∈Finset.range n,1/((i:ℝ)+1))/Real.log (n:ℝ) := by
    change (∫ ω,T (μ:=μ) X n ω / Real.log (n:ℝ) ∂μ) = _
    rw [integral_div,mean_T X hm hi hl]
  simpa only [E] using harmonicLimit
theorem full_counterexample (L:LevyInput Ω) :
    StrictMono Blocks.a ∧ (∀ k:ℕ,0 < k→0<Blocks.a k) ∧
    Tendsto Blocks.a atTop atTop ∧
    Blocks.a =O[atTop] (fun k:ℕ=>Real.sqrt ((k:ℝ)*Real.log (Real.log (k:ℝ)))) ∧
    (∀ k:ℕ,0 < k→0<p (μ:=μ) X k) ∧
    Summable (fun k:ℕ=>1/((k:ℝ)^2*p (μ:=μ) X k)) ∧
    Summable (fun k:ℕ=>Real.log (k:ℝ)/((k:ℝ)^(3/2:ℝ)*p (μ:=μ) X k)) ∧
    μ {ω|∃ᶠ k in atTop,Blocks.a k<S X k ω}=1 ∧
    (∀ᵐ ω ∂μ,Tendsto (fun k=>average (μ:=μ) X k ω) atTop (𝓝 0)) ∧
    Tendsto (fun k=>∫ ω,average (μ:=μ) X k ω ∂μ) atTop (𝓝 1) :=
  ⟨Blocks.a_strict,fun _ h=>Blocks.a_pos h,Blocks.a_tendsto,Blocks.a_bigO,
    fun _ h=>p_pos X hm hi hl h,(prob_sums X hm hi hl).1,(prob_sums X hm hi hl).2,
    prob_cross X hm hi hl,ae_average_zero X hm hi hl L,mean_average X hm hi hl⟩
-- The canonical product measure is instantiated and audited in Main via full_counterexample.
end CFR
