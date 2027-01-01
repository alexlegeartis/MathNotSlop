import StrictMeasure
import Mathlib.Analysis.Normed.Group.FunctionSeries
open scoped BigOperators ENNReal
open Filter Topology MeasureTheory Finset
namespace MS
noncomputable section

/-- Coefficients of 1−sqrt(1−t), indexed from the first positive power. -/
structure SqrtSeries where
  b : ℕ→ℝ
  pos : ∀ k,0<b k
  sum_one : HasSum b 1
  formula : ∀ t : ℝ, 0≤t → t≤1 → 1-Real.sqrt (1-t)=∑' k,b k*t^(k+1)
/-- Ordinary binomial theorem on [0,1] with positive coefficients, including
    convergence at t=1 for the square-root expansion. -/
def SqrtSeriesInput : Prop := Nonempty SqrtSeries
structure PolarSeries (n : ℕ) where
  c : ℕ→ℝ
  pos : ∀ k,0<c k
  summable : Summable c
  formula : ∀ t : ℝ, 0≤t → t≤1 → (1/((n:ℝ)-t))^n=∑' k,c k*t^k
/-- The convergent ordinary negative integer binomial series, n>1. -/
def PolarSeriesInput : Prop := ∀ n : ℕ, 2≤n → Nonempty (PolarSeries n)

section General
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (σ : Measure X) [IsFiniteMeasure σ] (B : SqrtSeries)
variable (F : ℕ→X→ℝ)

def trunc (N : ℕ) (x : X) := ∑ k∈range N,B.b k*F k x
def total (x : X) := ∑' k,B.b k*F k x
lemma bsum_le (N : ℕ) : ∑ k∈range N,B.b k≤1 := by
  rw [←B.sum_one.tsum_eq]
  exact B.sum_one.summable.sum_le_tsum _ (fun k _=>(B.pos k).le)
lemma trunc_nonneg (hF : ∀ k x,0≤F k x) (N : ℕ) (x : X) : 0≤trunc B F N x :=
  sum_nonneg fun k _=>mul_nonneg (B.pos k).le (hF k x)
lemma trunc_le_one (hF : ∀ k x,F k x≤1) (N : ℕ) (x : X) : trunc B F N x≤1 := by
  unfold trunc
  exact (sum_le_sum fun k _=>mul_le_of_le_one_right (B.pos k).le (hF k x)).trans (bsum_le B N)
lemma total_summable (h0 : ∀ k x,0≤F k x) (h1 : ∀ k x,F k x≤1) (x : X) : Summable (fun k=>B.b k*F k x) :=
  Summable.of_nonneg_of_le (fun k=>mul_nonneg (B.pos k).le (h0 k x)) (fun k=>mul_le_of_le_one_right (B.pos k).le (h1 k x)) B.sum_one.summable
lemma total_nonneg (h0 : ∀ k x,0≤F k x) (x : X) : 0≤total B F x := tsum_nonneg fun k=>mul_nonneg (B.pos k).le (h0 k x)
lemma total_le_one (h0 : ∀ k x,0≤F k x) (h1 : ∀ k x,F k x≤1) (x : X) : total B F x≤1 := by
  unfold total; rw [←B.sum_one.tsum_eq]
  exact (total_summable B F h0 h1 x).tsum_le_tsum (fun k=>mul_le_of_le_one_right (B.pos k).le (h1 k x)) B.sum_one.summable
lemma total_cont (h0 : ∀ k x,0≤F k x) (h1 : ∀ k x,F k x≤1) (hcont : ∀ k,Continuous (F k)) : Continuous (total B F) := by
  apply continuous_tsum (fun k=>continuous_const.mul (hcont k)) B.sum_one.summable
  intro k x; change ‖B.b k*F k x‖≤B.b k; rw [Real.norm_of_nonneg (mul_nonneg (B.pos k).le (h0 k x))]; exact mul_le_of_le_one_right (B.pos k).le (h1 k x)
lemma trunc_cont (hcont : ∀ k,Continuous (F k)) (N : ℕ) : Continuous (trunc B F N) :=
  continuous_finsetSum _ fun k _=>continuous_const.mul (hcont k)
lemma trunc_tendsto (h0 : ∀ k x,0≤F k x) (h1 : ∀ k x,F k x≤1) (x : X) : Tendsto (fun N=>trunc B F N x) atTop (𝓝 (total B F x)) :=
  (total_summable B F h0 h1 x).hasSum.tendsto_sum_nat

def tailMoment (N r : ℕ) (j : ℕ→ℕ) (m : ℕ) : ℝ :=
  ∫ x, (∏ i∈range r,F (j i) x) * trunc B F N x ^ m ∂σ
lemma tail_integrable (h0 : ∀ k x,0≤F k x) (h1 : ∀ k x,F k x≤1) (hcont : ∀ k,Continuous (F k))
    (N r : ℕ) (j : ℕ→ℕ) (m : ℕ) : Integrable (fun x=>(∏ i∈range r,F (j i) x)*trunc B F N x ^m) σ := by
  apply Integrable.of_bound (C:=1)
  · apply Continuous.aestronglyMeasurable
    exact (continuous_finsetProd _ fun i _=>hcont _).mul ((trunc_cont B F hcont N).pow m)
  · apply ae_of_all; intro x
    have hp : 0≤∏ i∈range r,F (j i) x := prod_nonneg fun i _=>h0 _ _
    have hp1 : (∏ i∈range r,F (j i) x)≤1 := prod_le_one (fun i _=>h0 _ _) (fun i _=>h1 _ _)
    have ht := trunc_nonneg B F h0 N x
    rw [Real.norm_of_nonneg (mul_nonneg hp (pow_nonneg ht _))]
    exact mul_le_one₀ hp1 (pow_nonneg ht _) (pow_le_one₀ ht (trunc_le_one B F h1 N x))
lemma tail_zero (N r : ℕ) (j : ℕ→ℕ) : tailMoment σ B F N r j 0=∫ x,∏ i∈range r,F (j i) x ∂σ := by simp [tailMoment]
lemma tail_expand (h0 : ∀ k x,0≤F k x) (h1 : ∀ k x,F k x≤1) (hcont : ∀ k,Continuous (F k))
    (N r : ℕ) (j : ℕ→ℕ) (m : ℕ) :
    tailMoment σ B F N r j (m+1)=∑ k∈range N,B.b k*tailMoment σ B F N (r+1) (Function.update j r k) m := by
  unfold tailMoment
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum _ (fun k _=>(tail_integrable σ B F h0 h1 hcont N (r+1) (Function.update j r k) m).const_mul _)]
  apply integral_congr_ae; apply ae_of_all; intro x
  change (∏ i∈range r,F (j i) x) * trunc B F N x^(m+1) = ∑ k∈range N,B.b k*((∏ i∈range (r+1),F (Function.update j r k i) x)*trunc B F N x^m)
  rw [pow_succ,←mul_assoc]
  conv_lhs => arg 2; unfold trunc
  rw [mul_sum]
  apply sum_congr rfl; intro k hk
  have he : (∏ i∈range r,F (Function.update j r k i) x)=∏ i∈range r,F (j i) x := by
    apply prod_congr rfl; intro i hi; rw [Function.update_of_ne (mem_range.mp hi).ne]
  rw [prod_range_succ,he,Function.update_self]
  ring

variable (G : ℕ→X→ℝ)
def MixCmp : Prop := ∀ r (j : ℕ→ℕ), (∫ x,∏ i∈range r,F (j i) x ∂σ) ≤ ∫ x,∏ i∈range r,G (j i) x ∂σ
lemma tail_cmp (hF0 : ∀ k x,0≤F k x) (hF1 : ∀ k x,F k x≤1) (hFc : ∀ k,Continuous (F k))
    (hG0 : ∀ k x,0≤G k x) (hG1 : ∀ k x,G k x≤1) (hGc : ∀ k,Continuous (G k)) (h : MixCmp σ F G)
    (N r : ℕ) (j : ℕ→ℕ) (m : ℕ) : tailMoment σ B F N r j m≤tailMoment σ B G N r j m := by
  induction m generalizing r j with
  | zero => rw [tail_zero,tail_zero]; exact h r j
  | succ m ih =>
    rw [tail_expand σ B F hF0 hF1 hFc,tail_expand σ B G hG0 hG1 hGc]
    apply sum_le_sum; intro k hk
    exact mul_le_mul_of_nonneg_left (ih (r+1) (Function.update j r k)) (B.pos k).le

lemma finite_gap {T : Finset ℕ} {u v w : ℕ→ℝ} {i : ℕ} (hi : i∈T) (hw : ∀ k∈T,0≤w k) (h : ∀ k∈T,u k≤v k) :
    (∑ k∈T,w k*u k)+w i*(v i-u i)≤∑ k∈T,w k*v k := by
  have hh := single_le_sum (f:=fun k=>w k*v k-w k*u k) (fun k hk=>sub_nonneg.mpr (mul_le_mul_of_nonneg_left (h k hk) (hw k hk))) hi
  rw [sum_sub_distrib] at hh
  linarith
lemma tail_gap (hF0 : ∀ k x,0≤F k x) (hF1 : ∀ k x,F k x≤1) (hFc : ∀ k,Continuous (F k))
    (hG0 : ∀ k x,0≤G k x) (hG1 : ∀ k x,G k x≤1) (hGc : ∀ k,Continuous (G k)) (h : MixCmp σ F G)
    (N r : ℕ) (j : ℕ→ℕ) (m k : ℕ) (hk : k<N) :
    tailMoment σ B F N r j (m+1)+B.b k*(tailMoment σ B G N (r+1) (Function.update j r k) m-tailMoment σ B F N (r+1) (Function.update j r k) m) ≤ tailMoment σ B G N r j (m+1) := by
  rw [tail_expand σ B F hF0 hF1 hFc,tail_expand σ B G hG0 hG1 hGc]
  exact finite_gap (mem_range.mpr hk) (fun k _=>(B.pos k).le) (fun k _=>tail_cmp σ B F G hF0 hF1 hFc hG0 hG1 hGc h N (r+1) (Function.update j r k) m)

lemma trunc_pow_limit (h0 : ∀ k x,0≤F k x) (h1 : ∀ k x,F k x≤1) (hcont : ∀ k,Continuous (F k)) (m : ℕ) :
    Tendsto (fun N=>∫ x,trunc B F N x^m ∂σ) atTop (𝓝 (∫ x,total B F x^m ∂σ)) := by
  apply tendsto_integral_filter_of_norm_le_const
  · exact Eventually.of_forall fun N=>((trunc_cont B F hcont N).pow m).aestronglyMeasurable
  · refine ⟨1,Eventually.of_forall fun N=>ae_of_all _ fun x=>?_⟩
    rw [Real.norm_of_nonneg (pow_nonneg (trunc_nonneg B F h0 N x) _)]
    exact pow_le_one₀ (trunc_nonneg B F h0 N x) (trunc_le_one B F h1 N x)
  · exact ae_of_all _ (fun x=>(trunc_tendsto B F h0 h1 x).pow m)

theorem total_pow_cmp (hF0 : ∀ k x,0≤F k x) (hF1 : ∀ k x,F k x≤1) (hFc : ∀ k,Continuous (F k))
    (hG0 : ∀ k x,0≤G k x) (hG1 : ∀ k x,G k x≤1) (hGc : ∀ k,Continuous (G k)) (h : MixCmp σ F G) (m : ℕ) :
    (∫ x,total B F x^m ∂σ) ≤ ∫ x,total B G x^m ∂σ := by
  apply le_of_tendsto_of_tendsto (trunc_pow_limit σ B F hF0 hF1 hFc m) (trunc_pow_limit σ B G hG0 hG1 hGc m)
  exact Eventually.of_forall fun N=>by simpa [tailMoment] using tail_cmp σ B F G hF0 hF1 hFc hG0 hG1 hGc h N 0 (fun _=>0) m

theorem total_pow_two_strict (hF0 : ∀ k x,0≤F k x) (hF1 : ∀ k x,F k x≤1) (hFc : ∀ k,Continuous (F k))
    (hG0 : ∀ k x,0≤G k x) (hG1 : ∀ k x,G k x≤1) (hGc : ∀ k,Continuous (G k)) (h : MixCmp σ F G)
    (hstrict : (∫ x,F 1 x^2 ∂σ)<∫ x,G 1 x^2 ∂σ) : (∫ x,total B F x^2 ∂σ)<∫ x,total B G x^2 ∂σ := by
  let d := (∫ x,G 1 x^2 ∂σ)-(∫ x,F 1 x^2 ∂σ)
  have hd : 0<d := sub_pos.mpr hstrict
  have H (N : ℕ) (hN : 1<N) : (∫ x,trunc B F N x^2 ∂σ)+B.b 1*B.b 1*d ≤ ∫ x,trunc B G N x^2 ∂σ := by
    have h1 := tail_gap σ B F G hF0 hF1 hFc hG0 hG1 hGc h N 1 (fun _=>1) 0 1 hN
    have h2 := tail_gap σ B F G hF0 hF1 hFc hG0 hG1 hGc h N 0 (fun _=>1) 1 1 hN
    have he (H : ℕ→X→ℝ) : tailMoment σ B H N 2 (Function.update (fun _=>1) 1 1) 0=∫ x,H 1 x^2 ∂σ := by
      rw [tail_zero]; apply integral_congr_ae; apply ae_of_all; intro x
      simp [prod_range_succ,pow_two,Function.update]
    have hf1 : Function.update (fun _ : ℕ=>1) 0 1=(fun _=>1) := by funext i; by_cases h : i=0 <;> simp [h]
    rw [hf1] at h2
    rw [he,he] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (B.pos 1).le
    simp only [tailMoment,prod_range_zero,one_mul] at h2 ⊢
    -- h3 bounds the deficit of the first appended index.
    change (∫ x,trunc B F N x^2 ∂σ)+B.b 1*(tailMoment σ B G N 1 (fun _=>1) 1-tailMoment σ B F N 1 (fun _=>1) 1) ≤ _ at h2
    unfold d
    linarith
  have hlim := le_of_tendsto_of_tendsto ((trunc_pow_limit σ B F hF0 hF1 hFc 2).add tendsto_const_nhds) (trunc_pow_limit σ B G hG0 hG1 hGc 2)
    (eventually_atTop.2 ⟨2,fun N hN=>H N (by omega)⟩)
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity [B.pos 1])) hlim

end General
end
end MS
