import Envelope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace BKV
noncomputable section
def mean (d : ℕ→ℝ) (n : ℕ) : ℝ := (∑ i∈Finset.range n,d i)/n
variable {k : ℕ} (μ : Measure (Sample k)) [IsProbabilityMeasure μ]
def avgLog (d : ℕ→ℝ) (n : ℕ) (p : Param k) : ℝ :=
  (∑ i∈Finset.range n, logDensity μ p (d i))/n
def slowBound (k : ℕ) (a m : ℝ) : ℝ :=
  Real.log a-a*m+(k:ℝ)*Real.log (1+a*m)
lemma mean_pos (d : ℕ→ℝ) {n : ℕ} (hn : 0<n) (hd : ∀ i,0<d i) : 0<mean d n :=
  div_pos (Finset.sum_pos (fun i _ => hd i) ⟨0,Finset.mem_range.mpr hn⟩) (Nat.cast_pos.mpr hn)
lemma log_jensen (d : ℕ→ℝ) {n : ℕ} (hn : 0<n) (hd : ∀ i,0<d i) {a : ℝ} (ha : 0<a) :
    (∑ i∈Finset.range n, Real.log (1+a*d i))/n≤Real.log (1+a*mean d n) := by
  let M := 1+a*mean d n
  have hM : 0<M := by dsimp [M]; exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le (mean_pos d hn hd).le)
  have H (i : ℕ) : Real.log (1+a*d i)≤Real.log M+((1+a*d i)/M-1) := by
    have hA : 0<1+a*d i := add_pos zero_lt_one (mul_pos ha (hd i))
    have H' := Real.log_le_sub_one_of_pos (div_pos hA hM)
    rw [Real.log_div hA.ne' hM.ne'] at H'
    linarith
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).2
  apply (Finset.sum_le_sum (fun i _ => H i)).trans_eq
  have hs : ∑ i∈Finset.range n,(1+a*d i)=n*M := by
    simp [M,mean,Finset.sum_add_distrib]
    rw [←Finset.mul_sum]
    field_simp [Nat.cast_ne_zero.mpr hn.ne'] <;> ring
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,hs]
  field_simp [hM.ne'] <;> simp [M] <;> ring
lemma avgLog_upper (hμ : UnitExpLaw μ) (d : ℕ→ℝ) {n : ℕ} (hn : 0<n)
    (hd : ∀ i,0<d i) {p : Param k} (hp : Good p) :
    avgLog μ d n p≤slowBound k p.1 (mean d n) := by
  unfold avgLog slowBound
  have H := Finset.sum_le_sum (s:=Finset.range n) (fun i _ => log_density_upper μ hμ hp (hd i))
  have hh := (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn)).2 H
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum] at hh
  have hJ := log_jensen d hn hd hp.1
  unfold mean at ⊢ hJ
  have he : ((∑ _i∈Finset.range n, Real.log p.1)-p.1*(∑ i∈Finset.range n,d i)+
      (k:ℝ)*(∑ i∈Finset.range n,Real.log (1+p.1*d i)))/(n:ℝ) =
      Real.log p.1-p.1*((∑ i∈Finset.range n,d i)/n)+(k:ℝ)*((∑ i∈Finset.range n,Real.log (1+p.1*d i))/n) := by
    simp
    field_simp [Nat.cast_ne_zero.mpr hn.ne'] <;> ring
  rw [he] at hh
  exact hh.trans (by linarith only [mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg (α:=ℝ) k)])
/-- Uniform in the empirical mean in a fixed positive interval. -/
def majorant (k : ℕ) (lo hi a : ℝ) : ℝ :=
  Real.log a-a*lo+(k:ℝ)*Real.log (1+a*hi)
lemma upper_majorant (k : ℕ) {lo hi a m : ℝ} (hlo : 0<lo) (hm : m∈Icc lo hi) (ha : 0<a) :
    slowBound k a m≤majorant k lo hi a := by
  have h1 := mul_le_mul_of_nonneg_left hm.1 ha.le
  have h2 := Real.log_le_log (show 0<1+a*m from add_pos zero_lt_one (mul_pos ha (hlo.trans_le hm.1))) (show 1+a*m≤1+a*hi by nlinarith only [mul_le_mul_of_nonneg_left hm.2 ha.le])
  unfold slowBound majorant
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) k)]
lemma majorant_zero (k : ℕ) (lo hi : ℝ) : Tendsto (majorant k lo hi) (𝓝[>] (0:ℝ)) atBot := by
  have h₁ : Tendsto (fun a : ℝ => -(a*lo)+(k:ℝ)*Real.log (1+a*hi)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have H : ContinuousAt (fun a : ℝ => -(a*lo)+(k:ℝ)*Real.log (1+a*hi)) 0 := by
      apply ContinuousAt.add (by fun_prop)
      exact continuousAt_const.mul ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).log (by simp))
    simpa using H.tendsto.mono_left nhdsWithin_le_nhds
  convert Real.tendsto_log_nhdsGT_zero.atBot_add h₁ using 1
  ext a; unfold majorant; ring
lemma majorant_top (k : ℕ) {lo hi : ℝ} (hlo : 0<lo) (hhi : 0<hi) :
    Tendsto (majorant k lo hi) atTop atBot := by
  have H1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have H2 : Tendsto (fun a : ℝ => 1+a*hi) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_id.atTop_mul_const hhi)
  have H3 : Tendsto (fun a : ℝ => (1+a*hi)/a) atTop (𝓝 hi) := by
    have H := (tendsto_inv_atTop_zero.add_const hi : Tendsto (fun a : ℝ => a⁻¹+hi) atTop (𝓝 (0+hi)))
    rw [zero_add] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
    field_simp [ha.ne'] <;> ring
  have H4 : Tendsto (fun a : ℝ => Real.log (1+a*hi)/a) atTop (𝓝 0) := by
    have H := ((H1.comp H2).mul H3)
    rw [zero_mul] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
    change Real.log (1+a*hi)/(1+a*hi)*((1+a*hi)/a)=_
    field_simp [show 1+a*hi≠0 by positivity] <;> ring
  have H5 : Tendsto (fun a : ℝ => Real.log a/a-lo+(k:ℝ)*(Real.log (1+a*hi)/a)) atTop (𝓝 (-lo)) := by
    simpa using (H1.sub_const lo).add (H4.const_mul (k:ℝ))
  have H6 : Tendsto (fun a : ℝ => -(Real.log a/a-lo+(k:ℝ)*(Real.log (1+a*hi)/a))) atTop (𝓝 lo) := by
    simpa using H5.neg
  have H7 := (tendsto_id : Tendsto (fun a : ℝ=>a) atTop atTop).atTop_mul_pos hlo H6
  apply (tendsto_neg_atTop_atBot.comp H7).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  change -(a*(-(Real.log a/a-lo+(k:ℝ)*(Real.log (1+a*hi)/a))))=_
  unfold majorant
  field_simp [ha.ne'] <;> ring
end
end BKV
