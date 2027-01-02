import ProbWeights
import Harmonic
import RatioBounds
import AlmostSure
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal
noncomputable section
namespace CFR
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable (X:ℕ→Ω→ℝ)
def w (k:ℕ) (ω:Ω) : ℝ := if Blocks.a k<S X k ω then (1:ℝ)/((k:ℝ)*p (μ:=μ) X k) else 0
def T (r:ℕ) (ω:Ω) := ∑ i∈Finset.range r,w (μ:=μ) X (i+1) ω
def R (l r:ℕ) (ω:Ω) := ∑ i∈Finset.Ico l r,w (μ:=μ) X (i+1) ω
lemma w_indicator (k:ℕ) :
    w (μ:=μ) X k = {ω | Blocks.a k<S X k ω}.indicator (fun _=>1/((k:ℝ)*p (μ:=μ) X k)) := by
  ext ω; rfl
lemma w_meas (hm:∀ i,Measurable (X i)) (k:ℕ) : Measurable (w (μ:=μ) X k) := by
  rw [w_indicator]
  exact measurable_const.indicator (measurableSet_lt measurable_const (S_meas X hm k))
lemma w_int (hm:∀ i,Measurable (X i)) (k:ℕ) : Integrable (w (μ:=μ) X k) μ := by
  rw [w_indicator]
  exact (integrable_const _).indicator (measurableSet_lt measurable_const (S_meas X hm k))
lemma w_nonneg (k:ℕ) (ω:Ω) : 0≤w (μ:=μ) X k ω := by
  unfold w
  split_ifs
  · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
  · exact le_rfl
lemma w_zero {k:ℕ} {ω:Ω} (h:S X k ω≤Blocks.a k) : w (μ:=μ) X k ω=0 := by
  simp [w,not_lt_of_ge h]
lemma mean_w (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
    (hl:∀ i,μ.map (X i)=gaussianReal 0 1) {k:ℕ} (hk:0 < k) :
    ∫ ω,w (μ:=μ) X k ω ∂μ = 1/(k:ℝ) := by
  rw [w_indicator,integral_indicator_const _ (measurableSet_lt measurable_const (S_meas X hm k))]
  change p (μ:=μ) X k * (1/((k:ℝ)*p (μ:=μ) X k))=_
  have hp := p_pos X hm hi hl hk
  field_simp [hp.ne',show (k:ℝ)≠0 by exact_mod_cast hk.ne']
lemma T_nonneg (r:ℕ) (ω:Ω) : 0≤T (μ:=μ) X r ω :=
  Finset.sum_nonneg fun _ _=>w_nonneg X _ _
lemma R_nonneg (l r:ℕ) (ω:Ω) : 0≤R (μ:=μ) X l r ω :=
  Finset.sum_nonneg fun _ _=>w_nonneg X _ _
lemma T_mono (ω:Ω) : Monotone (fun r=>T (μ:=μ) X r ω) := by
  intro i j h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun k _ _=>w_nonneg X _ _)
lemma T_add_R (l r:ℕ) (h:l≤r) (ω:Ω) :
    T (μ:=μ) X l ω+R (μ:=μ) X l r ω=T (μ:=μ) X r ω := by
  unfold T R
  exact Finset.sum_range_add_sum_Ico _ h
lemma R_eq_zero {l r:ℕ} {ω:Ω} (h:∀ k,l < k→k≤r→S X k ω≤Blocks.a k) :
    R (μ:=μ) X l r ω=0 := by
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hi
  exact w_zero X (h (i+1) (by omega) (by omega))
lemma T_meas (hm:∀ i,Measurable (X i)) (r:ℕ) : Measurable (T (μ:=μ) X r) :=
  Finset.measurable_fun_sum _ (fun i _=>w_meas X hm _)
lemma R_meas (hm:∀ i,Measurable (X i)) (l r:ℕ) : Measurable (R (μ:=μ) X l r) :=
  Finset.measurable_fun_sum _ (fun i _=>w_meas X hm _)
lemma T_int (hm:∀ i,Measurable (X i)) (r:ℕ) : Integrable (T (μ:=μ) X r) μ :=
  integrable_finsetSum _ (fun i _=>w_int X hm _)
lemma R_int (hm:∀ i,Measurable (X i)) (l r:ℕ) : Integrable (R (μ:=μ) X l r) μ :=
  integrable_finsetSum _ (fun i _=>w_int X hm _)
lemma mean_T (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
    (hl:∀ i,μ.map (X i)=gaussianReal 0 1) (r:ℕ) :
    ∫ ω,T (μ:=μ) X r ω ∂μ = ∑ i∈Finset.range r,1/((i:ℝ)+1) := by
  unfold T
  rw [integral_finsetSum _ (fun i _=>w_int X hm (i+1))]
  apply Finset.sum_congr rfl
  intro i _
  rw [mean_w X hm hi hl (Nat.succ_pos i),Nat.cast_succ]
lemma mean_R (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
    (hl:∀ i,μ.map (X i)=gaussianReal 0 1) (l r:ℕ) :
    ∫ ω,R (μ:=μ) X l r ω ∂μ = ∑ i∈Finset.Ico l r,1/((i:ℝ)+1) := by
  unfold R
  rw [integral_finsetSum _ (fun i _=>w_int X hm (i+1))]
  apply Finset.sum_congr rfl
  intro i _
  rw [mean_w X hm hi hl (Nat.succ_pos i),Nat.cast_succ]
def F (j:ℕ) (ω:Ω) : ℝ :=
    (T (μ:=μ) X (Blocks.n j) ω+R (μ:=μ) X (Blocks.m (j+1)) (Blocks.n (j+1)) ω)/
      Real.log (Blocks.n (j+1):ℝ)
lemma logN_pos (j:ℕ) : 0<Real.log (Blocks.n (j+1):ℝ) := by
  apply Real.log_pos
  exact_mod_cast (show 1<Blocks.n (j+1) from lt_of_lt_of_le (by decide : 1<2) (Blocks.n_ge_two (Nat.succ_pos j)))
lemma F_nonneg (j:ℕ) (ω:Ω) : 0≤F (μ:=μ) X j ω :=
  div_nonneg (add_nonneg (T_nonneg X _ _) (R_nonneg X _ _ _)) (logN_pos j).le
lemma F_meas (hm:∀ i,Measurable (X i)) (j:ℕ) : Measurable (F (μ:=μ) X j) :=
  ((T_meas X hm _).add (R_meas X hm _ _)).div_const _
lemma F_int (hm:∀ i,Measurable (X i)) (j:ℕ) : Integrable (F (μ:=μ) X j) μ :=
  ((T_int X hm _).add (R_int X hm _ _)).div_const _
lemma F_meanBound (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
    (hl:∀ i,μ.map (X i)=gaussianReal 0 1) :
    ∀ᶠ j:ℕ in atTop, (∫ ω,F (μ:=μ) X j ω ∂μ)≤
      Real.log (Blocks.n j)/Real.log (Blocks.n (j+1))+
      (1+Real.log (2*((j:ℝ)+1)^4))/Real.log (Blocks.n (j+1)) := by
  have H := (tendsto_add_atTop_nat 1).eventually Blocks.m_lower
  filter_upwards [H,Blocks.m_gap] with j h1 hgap
  have hm' : 0<Blocks.m (j+1) := (Nat.zero_le _).trans_lt hgap
  have hm1 : 1≤Blocks.m (j+1) := Nat.succ_le_of_lt hm'
  have hn : Blocks.m (j+1)≤Blocks.n (j+1) := Nat.div_le_self _ _
  have K : 0<(Blocks.n (j+1):ℝ) := by exact_mod_cast Blocks.n_pos (Nat.succ_pos j)
  have L : Real.log (Blocks.n (j+1):ℝ) - Real.log (Blocks.m (j+1):ℝ) ≤
      Real.log (2*((j:ℝ)+1)^4) := by
    have H' := Real.log_le_log (show 0<(Blocks.n (j+1):ℝ)/(2*((j:ℝ)+1)^4) by positivity)
      (by simpa only [Nat.cast_add,Nat.cast_one] using h1)
    rw [Real.log_div K.ne' (by positivity)] at H'
    linarith
  have ET := harmonicBound (Blocks.n j)
  have ER := harmonicTail (Blocks.m (j+1)) (Blocks.n (j+1)) hm1 hn
  unfold F
  rw [integral_div,integral_add (T_int X hm _) (R_int X hm _ _),mean_T X hm hi hl,mean_R X hm hi hl,←add_div]
  exact div_le_div_of_nonneg_right (by linarith [ET,ER,L]) (logN_pos j).le
lemma ae_F_zero (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
    (hl:∀ i,μ.map (X i)=gaussianReal 0 1) :
    ∀ᵐ ω ∂μ,Tendsto (fun j=>F (μ:=μ) X j ω) atTop (𝓝 0) :=
  ae_sum_zero (F (μ:=μ) X) (F_meas X hm) (F_int X hm) (F_nonneg X)
    _ (Blocks.log_ratio.add Blocks.sum_pair.1) (F_meanBound X hm hi hl)
end CFR
