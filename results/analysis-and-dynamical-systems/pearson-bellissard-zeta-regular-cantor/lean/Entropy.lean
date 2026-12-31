import BoundedCompanion
import Mathlib.Analysis.Calculus.Deriv.Slope
open Set Filter Function Finset MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal Topology BigOperators
namespace PB
noncomputable section

def binaryEntropy (p : ℝ) : ℝ := -(p*Real.log p+(1-p)*Real.log (1-p))
def binaryBranchCoeff (p s t : ℝ) : ℝ := p^(t/s)+(1-p)^(t/s)
def binaryBranchSeries (w p s t : ℝ) : ℝ := ∑' n : ℕ,w^t*(binaryBranchCoeff p s t)^n

theorem entropy_pos {p : ℝ} (hp : 0<p) (hp1 : p<1) : 0<binaryEntropy p := by
  unfold binaryEntropy
  have h1 := mul_neg_of_pos_of_neg hp (Real.log_neg hp hp1)
  have hq : 0<1-p := by linarith
  have h2 := mul_neg_of_pos_of_neg hq (Real.log_neg hq (by linarith))
  linarith

theorem binary_coeff_range {p s t : ℝ} (hp : 0<p) (hp1 : p<1) (hs : 0<s) (ht : s<t) :
    0<binaryBranchCoeff p s t ∧ binaryBranchCoeff p s t<1 := by
  unfold binaryBranchCoeff
  have hq : 0<1-p := by linarith
  have ht1 : 1<t/s := (lt_div_iff₀ hs).mpr (by simpa using ht)
  have h1 := Real.rpow_lt_self_of_lt_one hp hp1 ht1
  have h2 := Real.rpow_lt_self_of_lt_one hq (by linarith) ht1
  exact ⟨add_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hq _),by linarith⟩

theorem binary_series_eq {w p s t : ℝ} (hp : 0<p) (hp1 : p<1) (hs : 0<s) (ht : s<t) :
    binaryBranchSeries w p s t=w^t/(1-binaryBranchCoeff p s t) := by
  unfold binaryBranchSeries
  rw [tsum_mul_left,tsum_geometric_of_lt_one (binary_coeff_range hp hp1 hs ht).1.le
    (binary_coeff_range hp hp1 hs ht).2,div_eq_mul_inv]

theorem binary_entropy_residue {w p s : ℝ} (hw : 0<w) (hp : 0<p) (hp1 : p<1) (hs : 0<s) :
    Tendsto (fun t=>(t-s)*binaryBranchSeries w p s t) (𝓝[>]s) (𝓝 (w^s*s/binaryEntropy p)) := by
  have hq : 0<1-p := by linarith
  have hH := entropy_pos hp hp1
  have hdt : HasDerivAt (fun t : ℝ=>t/s) (1/s) s := (hasDerivAt_id s).div_const s
  have h1 := hdt.const_rpow (a:=p) hp
  have h2 := hdt.const_rpow (a:=1-p) hq
  have hd : HasDerivAt (binaryBranchCoeff p s) (-binaryEntropy p/s) s := by
    have h := h1.add h2
    have he : Real.log p*(1/s)*p^(s/s)+Real.log (1-p)*(1/s)*(1-p)^(s/s) = -binaryEntropy p/s := by
      unfold binaryEntropy
      rw [div_self hs.ne']
      simp
      ring
    rw [he] at h
    exact h
  have he : binaryBranchCoeff p s s=1 := by simp [binaryBranchCoeff,div_self hs.ne']
  have hSlope := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  rw [slope_fun_def_field,he] at hSlope
  have hh : Tendsto (fun t=>(1-binaryBranchCoeff p s t)/(t-s)) (𝓝[>]s) (𝓝 (binaryEntropy p/s)) := by
    have hneg : Tendsto (fun t=>-((binaryBranchCoeff p s t-1)/(t-s))) (𝓝[>]s) (𝓝 (binaryEntropy p/s)) := by
      simpa only [neg_div,neg_neg] using hSlope.neg
    apply hneg.congr'
    exact Eventually.of_forall fun t=>by dsimp; rw [←neg_div]; congr 1; ring
  have hi := hh.inv₀ (div_pos hH hs).ne'
  have htend := ((Real.continuous_const_rpow hw.ne').continuousAt (x:=s)).tendsto.mono_left
    (show 𝓝[>]s≤𝓝 s from nhdsWithin_le_nhds)
  have hEq : w^s*(binaryEntropy p/s)⁻¹=w^s*s/binaryEntropy p := by field_simp [hs.ne',hH.ne']
  rw [←hEq]
  apply (htend.mul hi).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change s<t at ht
  rw [binary_series_eq hp hp1 hs ht,inv_div]
  ring

theorem unequal_half {A H G : ℝ} (ha : 0 < A) (hh : 0 < H) (hg : 0 < G)
    (hne : H ≠ G) : A/H / (A/H + A/G) ≠ 1/2 := by
  intro he
  have h := (div_eq_iff (ne_of_gt (add_pos (div_pos ha hh) (div_pos ha hg)))).mp he
  have heq : A/H = A/G := by linarith
  have hx := (div_eq_div_iff hh.ne' hg.ne').mp heq
  exact hne (mul_left_cancel₀ ha.ne' hx.symm)

theorem explicit_entropy_gap : binaryEntropy (1/2) ≠ binaryEntropy (1/4) := by
  have h2 : Real.log 16 < Real.log 27 := Real.log_lt_log (by norm_num) (by norm_num)
  rw [show (16:ℝ)=2^4 by norm_num,show (27:ℝ)=3^3 by norm_num,Real.log_pow,Real.log_pow] at h2
  unfold binaryEntropy
  rw [show (1:ℝ)-1/2=1/2 by norm_num,show (1:ℝ)-1/4=3/4 by norm_num,
    Real.log_div (by norm_num) (by norm_num),Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num),Real.log_one,
    show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  push_cast at h2 ⊢
  linarith

#print axioms binary_entropy_residue
#print axioms unequal_half
#print axioms explicit_entropy_gap
end
end PB
