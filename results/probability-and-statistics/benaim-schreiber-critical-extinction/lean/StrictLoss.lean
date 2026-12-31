import MeasurableModel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter Set Function Matrix Finset
namespace BS
noncomputable section
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω]
/-- Entrywise l1 matrix norm, an equivalent finite-dimensional matrix norm
in the source definition of the zero Lyapunov exponent. -/
def matrixMass (P : Mat ι) : ℝ := ∑ i,∑ j,|P i j|
def critGrowth (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (B : Ω→Mat ι) : Prop :=
  ∀ᵐ ω ∂μ,Tendsto (fun n : ℕ=>Real.log (matrixMass (linProd T B n ω))/(n:ℝ)) atTop (𝓝 0)
theorem dot_strict_mono (w x y : Vec ι) (hw : PP w) (hxy : ∀ i,x i<y i) :
    dot w x<dot w y := by
  unfold dot
  exact sum_lt_sum (fun i _=>mul_le_mul_of_nonneg_left (hxy i).le (hw i).le)
    ⟨Classical.choice inferInstance,mem_univ _,mul_lt_mul_of_pos_left (hxy _) (hw _)⟩
theorem rowSum_mass (P : Mat ι) (hP : MNN P) (w : Vec ι) (hw : simplex w) :
    dot w (P *ᵥ (fun _=>1))≤matrixMass P := by
  unfold dot matrixMass
  apply sum_le_sum
  intro i hi
  have hwi : w i≤1 := (single_le_sum (fun j _=>hw.1 j) hi).trans_eq hw.2
  have hh : 0≤∑ j,P i j := sum_nonneg fun j _=>hP i j
  change w i*(∑ j,P i j*1)≤∑ j,|P i j|
  simp only [mul_one,abs_of_nonneg (hP _ _)]
  exact mul_le_of_le_one_left hh hwi
def rprod (T : Ω→Ω) (r : Ω→ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ j∈range n,r (T^[j] ω)
theorem dual_product (T : Ω→Ω) (B : Ω→Mat ι) (w : Ω→Vec ι) (r : Ω→ℝ)
    (ω : Ω)
    (h : ∀j : ℕ,(B (T^[j] ω)).transpose *ᵥ w (T (T^[j] ω))=r (T^[j] ω) • w (T^[j] ω))
    (n : ℕ) :
    (linProd T B n ω).transpose *ᵥ w (T^[n] ω)=rprod T r n ω • w ω := by
  induction n with
  | zero=>simp [linProd,rprod]
  | succ n ih =>
    rw [lin_tail,Matrix.transpose_mul,← Matrix.mulVec_mulVec,Function.iterate_succ_apply',h,Matrix.mulVec_smul,ih,smul_smul]
    simp [rprod,Finset.prod_range_succ,mul_comm]
theorem dual_prod_bound (T : Ω→Ω) (B : Ω→Mat ι) (w : Ω→Vec ι) (r : Ω→ℝ)
    (hB : ∀ω,MNN (B ω)) (ω : Ω)
    (h : ∀j : ℕ,(B (T^[j] ω)).transpose *ᵥ w (T (T^[j] ω))=r (T^[j] ω) • w (T^[j] ω))
    (hw : ∀j : ℕ,simplex (w (T^[j] ω))) (n : ℕ) :
    rprod T r n ω≤matrixMass (linProd T B n ω) := by
  have hdot := dot_mulVec (w (T^[n] ω)) (fun _=>1) (linProd T B n ω)
  rw [dual_product T B w r ω h n,dot_smul] at hdot
  have hs : dot (w ω) (fun _=>1)=1 := by
    simpa [dot] using (hw 0).2
  rw [hs,mul_one] at hdot
  rw [← hdot]
  exact rowSum_mass _ (lin_nn T B hB n ω) _ (hw n)
/-- The actual new strict inequality for the compact pullback maximum. -/
theorem maxM_step (T : Ω ≃ᵐ Ω) (A : Ω→Vec ι→Mat ι) (x : Vec ι) (hx : NN x)
    (hA : ∀ω x,NN x→MNN (A ω x))
    (hf : ∀ω,ContinuousOn (pop A ω) (cone (ι:=ι))) (hc : A5 A)
    (w : Ω→Vec ι) (r : Ω→ℝ) (ω : Ω)
    (hw : PP (w ω)) (hwt : PP (w (T ω))) (hr : 0<r ω)
    (hcov : (A ω 0).transpose *ᵥ w (T ω)=r ω • w ω)
    (hb : ∃R:ℝ,∀n,‖pull T A x n ω‖≤R)
    (hbt : ∃R:ℝ,∀n,‖pull T A x n (T ω)‖≤R)
    (hpos : ∀ y∈omegaLim (fun n=>pull T A x n ω),y≠0→PP y) :
    0≤maxM T A x w ω ∧ 0≤maxM T A x w (T ω) ∧
    maxM T A x w (T ω)≤r ω*maxM T A x w ω ∧
    (0<maxM T A x w (T ω)→maxM T A x w (T ω)<r ω*maxM T A x w ω) := by
  have hnn : ∀ e n,NN (pull T A x n e) := fun e n=>traj_nn T A hA n _ _ hx
  have h0 := Mval_nonneg (fun n=>pull T A x n ω) (w ω) (pp_nn hw) (hnn ω) hb
  have ht0 := Mval_nonneg (fun n=>pull T A x n (T ω)) (w (T ω)) (pp_nn hwt) (hnn (T ω)) hbt
  obtain ⟨y,hy,hyM,hmax⟩ := Mval_max (fun n=>pull T A x n ω) (w ω) (hnn ω) hb
  obtain ⟨z,hz,hzM,hmaxz⟩ := Mval_max (fun n=>pull T A x n (T ω)) (w (T ω)) (hnn (T ω)) hbt
  have hI := pull_omega_invariant T A x hx hA hf ω 1 hb
  simp only [Function.iterate_one,traj,pop_zero] at hI
  change omegaLim (fun n=>pull T A x n (T ω))=pop A ω '' omegaLim (fun n=>pull T A x n ω) at hI
  rw [hI] at hz
  obtain ⟨q,hq,hqz⟩ := hz
  have hstrict : 0<maxM T A x w (T ω)→maxM T A x w (T ω)<r ω*maxM T A x w ω := by
    intro ht
    have hz0 : z≠0 := by
      intro he
      have hh : dot (w (T ω)) 0=0 := by simp [dot]
      rw [he,hh] at hzM
      exact ht.ne' hzM.symm
    have hq0 : q≠0 := by intro he; subst q; rw [pop_zero] at hqz; exact hz0 hqz.symm
    have hs := strict_competition A hc ω q (hpos q hq hq0)
    have hdot := dot_strict_mono _ _ _ hwt hs
    rw [hqz,dot_mulVec,hcov,dot_smul,hzM] at hdot
    exact hdot.trans_le (mul_le_mul_of_nonneg_left (hmax q hq) hr.le)
  refine ⟨h0,ht0,?_,hstrict⟩
  by_cases ht : 0<maxM T A x w (T ω)
  · exact (hstrict ht).le
  · have he : maxM T A x w (T ω)=0 := le_antisymm (le_of_not_gt ht) ht0
    rw [he]
    exact mul_nonneg hr.le h0

/-- Bounded measurable strict logarithmic loss. The harmless extension at
zero and clamp outside the conull domain make the function globally bounded. -/
def loss (r M Mnext : ℝ) : ℝ :=
  if 0<M then if 0<Mnext then max 0 (min 1 (Real.log (r*M/Mnext))) else 1 else 0
theorem loss_bounds (r M Mnext : ℝ) : 0≤loss r M Mnext ∧ loss r M Mnext≤1 := by
  unfold loss
  split_ifs with h h' <;> first | exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩ | norm_num
theorem loss_measurable (r M Q : Ω→ℝ) (hr : Measurable r) (hM : Measurable M) (hQ : Measurable Q) :
    Measurable (fun ω=>loss (r ω) (M ω) (Q ω)) := by
  unfold loss
  exact Measurable.ite (measurableSet_lt measurable_const hM)
    (Measurable.ite (measurableSet_lt measurable_const hQ)
      (measurable_const.max (measurable_const.min ((hr.mul hM).div hQ).log)) measurable_const)
    measurable_const
theorem loss_step (r M Q : ℝ) (hr : 0<r) (hM : 0≤M) (hQ : 0≤Q)
    (hle : Q≤r*M) (hlt : 0<Q→Q<r*M) :
    (0<M→0<loss r M Q) ∧ Q≤r*M*Real.exp (-loss r M Q) := by
  by_cases hm : 0<M
  · by_cases hq : 0<Q
    · have hratio : 1<r*M/Q := (lt_div_iff₀ hq).2 (by simpa using hlt hq)
      have hl := Real.log_pos hratio
      have ratio_pos : 0<r*M/Q := lt_trans zero_lt_one hratio
      have hd : 0<min 1 (Real.log (r*M/Q)) := lt_min (by norm_num) hl
      have he : loss r M Q=min 1 (Real.log (r*M/Q)) := by simp [loss,hm,hq,max_eq_right hd.le]
      have hδ : loss r M Q≤Real.log (r*M/Q) := by rw [he]; exact min_le_right _ _
      have hExp := Real.exp_le_exp.mpr hδ
      rw [Real.exp_log ratio_pos] at hExp
      have hmul := (le_div_iff₀ hq).1 hExp
      have hmul' := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-loss r M Q)).le
      have hh : Real.exp (loss r M Q)*Q*Real.exp (-loss r M Q)=Q := by
        calc
          _ = Q*(Real.exp (loss r M Q)*Real.exp (-loss r M Q)) := by ring
          _ = Q := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
      rw [hh] at hmul'
      exact ⟨fun _=>he ▸ hd,hmul'⟩
    · have hq0 : Q=0 := le_antisymm (le_of_not_gt hq) hQ
      have he : loss r M Q=1 := by simp [loss,hm,hq]
      exact ⟨fun _=>he ▸ (by norm_num),hq0 ▸ mul_nonneg (mul_nonneg hr.le hM) (Real.exp_pos _).le⟩
  · have hm0 : M=0 := le_antisymm (le_of_not_gt hm) hM
    have he : Q=0 := le_antisymm (by simpa [hm0] using hle) hQ
    exact ⟨fun h=>False.elim (hm h),by simp [hm0,he]⟩
end
end BS
