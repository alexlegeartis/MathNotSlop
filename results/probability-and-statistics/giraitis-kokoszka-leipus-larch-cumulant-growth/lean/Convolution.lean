import Limit
namespace Larch
noncomputable section
open scoped BigOperators ENNReal NNReal
open MeasureTheory Finset Filter Topology
def convolution (b : ℕ→ℝ) (u : ℕ) : ℝ := ∑' i,b i*b (u+i)
lemma convolution_summable (b : ℕ→ℝ) (hb : ∀ i,0≤b i)
    (hs : Summable (fun i=>b i^2)) (u : ℕ) : Summable (fun i=>b i*b (u+i)) := by
  have H := hs.comp_injective (i:=fun i : ℕ=>u+i) (by intro a b he; change u+a=u+b at he; omega)
  apply Summable.of_nonneg_of_le (fun i=>mul_nonneg (hb i) (hb _)) _ (hs.add H)
  intro i
  change b i*b (u+i)≤b i^2+b (u+i)^2
  nlinarith [sq_nonneg (b i-b (u+i)),sq_nonneg (b i),sq_nonneg (b (u+i))]
lemma lagSum_tendsto (b : ℕ→ℝ) (hb : ∀ i,0≤b i) (hs : Summable (fun i=>b i^2))
    (u : ℕ) : Tendsto (fun M=>lagSum b M u) atTop (𝓝 (convolution b u)) := by
  unfold convolution
  convert (convolution_summable b hb hs u).hasSum.tendsto_sum_nat using 1
  funext M
  unfold lagSum
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ=>b i*b (u+i)) M
lemma lagSum_le_convolution (b : ℕ→ℝ) (hb : ∀ i,0≤b i) (hs : Summable (fun i=>b i^2))
    (M u : ℕ) : lagSum b M u≤convolution b u := by
  unfold lagSum convolution
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>b i*b (u+i)) M]
  exact (convolution_summable b hb hs u).sum_le_tsum _ (fun i _=>mul_nonneg (hb i) (hb _))
/-- Exact infinite two-tail bound, corresponding to equation (4) of the note. -/
theorem convolution_lower_actual (wick : WickPolynomialLaw) (cont : CumulantContinuity)
    (sqcont : SquareContinuity) {μ : Measure Ω} (hμ : GaussianLaw μ)
    (b : ℕ→ℝ) (hb : ∀ j,0≤b j) (hs : Summable (fun i=>b i^2)) (R : ℤ→Ω→ℝ)
    (hR : ∀ t,MemLp (R t) 8 μ ∧ (∀ n,MemLp (returnTrunc b n t) 8 μ) ∧
      convergesLp μ 8 (fun n=>returnTrunc b n t) (R t))
    (h r s : ℕ) (hh : 0<h) :
    4*b (h-1)^2*convolution b r*convolution b s≤sourceC μ R h r s := by
  have H : Tendsto (fun M=>4*b (h-1)^2*lagSum b M r*lagSum b M s) atTop
      (𝓝 (4*b (h-1)^2*convolution b r*convolution b s)) :=
    ((tendsto_const_nhds (x:=4*b (h-1)^2)).mul (lagSum_tendsto b hb hs r)).mul (lagSum_tendsto b hb hs s)
  apply le_of_tendsto' (show Tendsto (fun M=>4*b (h-1)^2*lagSum b M r*lagSum b M s) atTop
    (𝓝 (4*b (h-1)^2*convolution b r*convolution b s)) from H)
  intro M
  exact finite_lower_actual wick cont sqcont hμ b hb R hR M h r s hh
/-- The note's explicit convolution lower bound (5); the finite prefix bound is
actually at least as strong, because 3^(d-1)≤1. -/
theorem convolution_power_lower {d c : ℝ} (hd : d<1/2) (hc : 0<c) {u : ℕ} (hu : 0<u) :
    c^2*(2:ℝ)^(d-1)*(3:ℝ)^(d-1)*(u:ℝ)^(2*d-1)≤convolution (powerWeights d c) u := by
  have H := lagSum_growth hd hc hu (le_refl u)
  have H' := lagSum_le_convolution (powerWeights d c) (fun j=>(powerWeights_pos hc j).le)
    (powerWeights_sq_summable hd) u u
  apply le_trans _ (H.trans H')
  unfold lagConst
  have H3 : (3:ℝ)^(d-1)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  calc
    _ ≤ (c^2*(2:ℝ)^(d-1)*1)*(u:ℝ)^(2*d-1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H3 (by positivity)) (by positivity)
    _ = _ := by ring

/-- All positive smallness ranges contain admissible coefficients with c arbitrarily small. -/
theorem arbitrarily_small_coeff {d η : ℝ} (hd : d<1/2) (hη : 0<η) :
    ∃ c : ℝ,0<c ∧ c<η ∧ (∑' j,powerWeights d c j^2)<1/100 := by
  let S := ∑' j,powerWeights d 1 j^2
  have hS : 0≤S := tsum_nonneg fun _=>sq_nonneg _
  let c := min (η/2) (1/(200*(S+1)))
  have hc : 0<c := by dsimp [c]; positivity
  have hcη : c<η := (min_le_left _ _).trans_lt (by linarith)
  have hcS : c≤1/(200*(S+1)) := min_le_right _ _
  have hc1 : c≤1 := by
    apply hcS.trans
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have H : c*(200*(S+1))≤1 := (le_div_iff₀ (by positivity)).1 hcS
  have H' : c*S≤1/200 := by nlinarith [hc.le]
  have HE : (∑' j,powerWeights d c j^2)=c^2*S := by
    unfold S powerWeights
    simp only [mul_pow,one_pow,one_mul,tsum_mul_left]
  refine ⟨c,hc,hcη,?_⟩
  rw [HE]
  calc
    _ ≤ (1:ℝ)*(c*S) := by
      rw [pow_two,mul_assoc]
      exact mul_le_mul_of_nonneg_right hc1 (mul_nonneg hc.le hS)
    _ < _ := by linarith

end
end Larch
#print axioms Larch.convolution_lower_actual
#print axioms Larch.convolution_power_lower
#print axioms Larch.arbitrarily_small_coeff
