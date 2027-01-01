import Toll

noncomputable section
open Filter Finset Set Real Metric
open scoped BigOperators Topology
namespace SplitLimit
lemma bounded_of_zero_limit {r:ℕ→ℝ} (hr:Tendsto r atTop (𝓝 0)):
    ∃ M:ℝ,0≤M ∧ ∀ n,|r n|≤M:=by
  obtain ⟨K,hK⟩:=eventually_atTop.mp (Metric.tendsto_nhds.mp hr 1 (by norm_num))
  refine ⟨1+∑ i∈range K,|r i|,by positivity,?_⟩; intro n
  by_cases hn:K≤n
  · have H:=hK n hn; rw [Real.dist_eq,sub_zero] at H; exact H.le.trans (by linarith [sum_nonneg (s:=range K) (fun i _=>abs_nonneg (r i))])
  · have H:=single_le_sum (f:=fun i=>|r i|) (fun _ _=>abs_nonneg _) (mem_range.mpr (lt_of_not_ge hn)); linarith

lemma tollW_bound {ell:ℕ→ℝ} {γ c M:ℝ} (hγ:0≤γ) (hM:0≤M) (hr:∀ n,|residual ell γ c n|≤M) (h1:ell 1=0) (J:ℕ→ℕ) (m:ℕ):
    |tollW J m ell|≤1+|c|+2*γ+2*M+γ*empEntropy J m:=by
  by_cases hm:m=0
  · subst m; simp [tollW,occupied,h1,empEntropy]; positivity
  rw [tollW_expand (Nat.pos_of_ne_zero hm) ell γ c]
  let n:ℝ:=(m:ℝ)+1
  have hn:0<n:=by unfold n; positivity
  have hn1:1≤n:=by unfold n; linarith [show 0≤(m:ℝ) by positivity]
  have hlog:0≤Real.log n:=Real.log_nonneg hn1
  have hlogb:Real.log n≤n:=by linarith [Real.log_le_sub_one_of_pos hn]
  have hf:=fraction_nonneg m; have hf1:=fraction_le_one m
  have hC:|(c+γ*Real.log n)/n|≤|c|+γ:=by
    rw [abs_div,abs_of_pos hn]
    apply (div_le_iff₀ hn).mpr
    have H:=abs_add_le c (γ*Real.log n)
    rw [abs_of_nonneg (mul_nonneg hγ hlog)] at H
    nlinarith [mul_le_mul_of_nonneg_left hlogb hγ,mul_le_mul_of_nonneg_left hn1 (abs_nonneg c)]
  have hE:|γ*(fraction m*empEntropy J m-fraction m*Real.log (fraction m))|≤γ*(empEntropy J m+1):=by
    have H:=entBound ⟨hf,hf1⟩; unfold entTerm at H
    have hp:0≤empEntropy J m:=empEntropy_nonneg ..
    have hb:0≤fraction m*empEntropy J m-fraction m*Real.log (fraction m):=by nlinarith [mul_nonneg hf hp,H.1]
    rw [abs_of_nonneg (mul_nonneg hγ hb)]
    apply mul_le_mul_of_nonneg_left _ hγ
    nlinarith [mul_le_mul_of_nonneg_right hf1 hp,H.2]
  have hR:=remainder_bound (J:=J) (m:=m) hM hr
  have hU:=hr (m+1)
  have H0:=abs_add_le (fraction m-(c+γ*Real.log n)/n-γ*(fraction m*empEntropy J m-fraction m*Real.log (fraction m))+remainderSum J m (residual ell γ c)) (-residual ell γ c (m+1))
  have H1:=abs_add_le (fraction m-(c+γ*Real.log n)/n-γ*(fraction m*empEntropy J m-fraction m*Real.log (fraction m))) (remainderSum J m (residual ell γ c))
  have H2:=abs_add_le (fraction m-(c+γ*Real.log n)/n) (-γ*(fraction m*empEntropy J m-fraction m*Real.log (fraction m)))
  have H3:=abs_add_le (fraction m) (-(c+γ*Real.log n)/n)
  rw [abs_of_nonneg hf,show -(c+γ*Real.log n)/n=-((c+γ*Real.log n)/n) by ring,abs_neg] at H3
  rw [show -γ*(fraction m*empEntropy J m-fraction m*Real.log (fraction m))= -(γ*(fraction m*empEntropy J m-fraction m*Real.log (fraction m))) by ring,abs_neg] at H2
  rw [abs_neg] at H0
  change |fraction m-(c+γ*Real.log n)/n-γ*(fraction m*empEntropy J m-fraction m*Real.log (fraction m))+remainderSum J m (residual ell γ c)-residual ell γ c (m+1)|≤_
  simp only [←sub_eq_add_neg] at H0 H2 H3
  nlinarith
end SplitLimit
