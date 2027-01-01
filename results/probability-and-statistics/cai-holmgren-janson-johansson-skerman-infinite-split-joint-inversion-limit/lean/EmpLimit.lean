import Empirical

noncomputable section
open Filter Finset Set Real Metric
open scoped BigOperators Topology
namespace SplitLimit
lemma empEntropy_prefix (J:ℕ→ℕ) (m K:ℕ):∑ i∈range K,entTerm (emp J m i)≤empEntropy J m:=by
  have he:Summable (fun i=>entTerm (emp J m i)):=summable_of_ne_finset_zero (s:=occupied J m) (fun i hi=>by rw [emp_zero hi,ent_zero])
  rw [←empirical_entropy_eq,entropy]
  exact he.sum_le_tsum _ (fun i _=>ent_nonneg (emp_nonneg ..) (emp_le_one ..))

-- Fatou lower bound from arbitrary finite prefixes, and the cross-entropy
-- upper bound from the conditional SLLN. No uniform support-size assumption.
theorem entropy_converges {J:ℕ→ℕ} {v:ℕ→ℝ} (hv:∀ i,0≤v i) (hs:Summable v) (hv1:∑' i,v i=1)
    (hj:∀ j,0<v (J j)) (he:Summable (fun i=>entTerm (v i)))
    (hcoord:∀ i,Tendsto (fun m=>emp J m i) atTop (𝓝 (v i)))
    (hcross:Tendsto (fun m=>average J m loss v) atTop (𝓝 (entropy v))):
    Tendsto (empEntropy J) atTop (𝓝 (entropy v)):=by
  apply Metric.tendsto_nhds.mpr; intro ε hε
  have hp:=he.hasSum.tendsto_sum_nat
  obtain ⟨K,hK⟩:=eventually_atTop.mp (Metric.tendsto_nhds.mp hp (ε/3) (by positivity))
  have hK':|∑ i∈range K,entTerm (v i)-entropy v|<ε/3:=by simpa [Real.dist_eq,entropy] using hK K le_rfl
  have Hprefix:Tendsto (fun m:ℕ=>∑ i∈range K,entTerm (emp J m i)) atTop (𝓝 (∑ i∈range K,entTerm (v i))):=by
    exact tendsto_finsetSum _ (fun i _=>ent_cont.continuousAt.tendsto.comp (hcoord i))
  filter_upwards [eventually_gt_atTop (0:ℕ),Metric.tendsto_nhds.mp Hprefix (ε/3) (by positivity),Metric.tendsto_nhds.mp hcross (ε/3) (by positivity)] with m hm hpre hcr
  rw [Real.dist_eq] at hpre hcr ⊢
  have hlow:=empEntropy_prefix J m K
  have hup:=entropy_le_cross hm hv hs hv1 (fun j _=>hj j)
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hpre).1,(abs_lt.mp hK').1],by linarith [(abs_lt.mp hcr).2]⟩

-- General countable mass convergence on ℕ: coordinate convergence and
-- convergence of total masses imply l1; Squared mass errors then vanish.
lemma l1_convergence {a:ℕ→ℕ→ℝ} {v:ℕ→ℝ} (ha:∀ n i,0≤a n i) (hv:∀ i,0≤v i)
    (hsa:∀ n,Summable (a n)) (hsv:Summable v)
    (htotal:Tendsto (fun n=>∑' i,a n i) atTop (𝓝 (∑' i,v i)))
    (hc:∀ i,Tendsto (fun n=>a n i) atTop (𝓝 (v i))) :
    Tendsto (fun n=>∑' i,|a n i-v i|) atTop (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr; intro ε hε
  obtain ⟨K,hK⟩:=eventually_atTop.mp (Metric.tendsto_nhds.mp hsv.hasSum.tendsto_sum_nat (ε/8) (by positivity))
  have htail: (∑' i,v i)-∑ i∈range K,v i<ε/8:=by
    have H:=hK K le_rfl; rw [Real.dist_eq] at H; linarith [(abs_lt.mp H).1]
  have hpre:Tendsto (fun n=>∑ i∈range K,a n i) atTop (𝓝 (∑ i∈range K,v i)):=tendsto_finsetSum _ (fun i _=>hc i)
  have hd:Tendsto (fun n=>∑ i∈range K,|a n i-v i|) atTop (𝓝 0):=by
    have H:=tendsto_finsetSum (range K) (fun i _=>continuous_abs.continuousAt.tendsto.comp ((hc i).sub (tendsto_const_nhds (x:=v i))))
    simpa using H
  filter_upwards [Metric.tendsto_nhds.mp htotal (ε/8) (by positivity),Metric.tendsto_nhds.mp hpre (ε/8) (by positivity),Metric.tendsto_nhds.mp hd (ε/4) (by positivity)] with n ht hp hd
  rw [Real.dist_eq] at ht hp hd ⊢; simp only [sub_zero] at hd ⊢
  have Hab (i:ℕ):|a n i-v i|≤a n i+v i:=by rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg,abs_of_nonneg (ha ..),abs_of_nonneg (hv i)])
  have Hsum:Summable (fun i=>|a n i-v i|):=Summable.of_nonneg_of_le (fun _=>abs_nonneg _) Hab ((hsa n).add hsv)
  have Hnn:0≤∑' i,|a n i-v i|:=tsum_nonneg (fun _=>abs_nonneg _)
  have Hbound:∑' i,|a n i-v i|≤∑ i∈range K,|a n i-v i|+((∑' i,a n i)-∑ i∈range K,a n i)+((∑' i,v i)-∑ i∈range K,v i):=by
    have H1:Summable (fun i=>if i∈range K then |a n i-v i| else a n i+v i):=Summable.of_nonneg_of_le (fun i=>by split_ifs <;> positivity [ha n i,hv i]) (fun i=>by split_ifs; exact Hab i; rfl) ((hsa n).add hsv)
    have Hb:=Hsum.tsum_le_tsum (fun i=>by split_ifs; rfl; exact Hab i) H1
    -- Decompose the tail by absolutely convergent indicator series.
    have HA:∑' i,(if i∈range K then |a n i-v i| else a n i+v i)=∑ i∈range K,|a n i-v i|+((∑' i,a n i)-∑ i∈range K,a n i)+((∑' i,v i)-∑ i∈range K,v i):=by
      have H2: (fun i=>if i∈range K then |a n i-v i| else a n i+v i) = (fun i=>a n i+v i+(if i∈range K then |a n i-v i|-(a n i+v i) else 0)):=by funext i; split_ifs <;> ring
      have HF:Summable (fun i=>if i∈range K then |a n i-v i|-(a n i+v i) else 0):=summable_of_ne_finset_zero (s:=range K) (fun i hi=>by simp [hi])
      have HE:(∑' i:ℕ,if i∈range K then |a n i-v i|-(a n i+v i) else 0)=∑ i∈range K,(|a n i-v i|-(a n i+v i)):=by
        rw [tsum_eq_sum (s:=range K) (fun i hi=>by simp [hi])]; exact sum_congr rfl (fun i hi=>if_pos hi)
      rw [H2,Summable.tsum_add ((hsa n).add hsv) HF,Summable.tsum_add (hsa n) hsv,HE,sum_sub_distrib,sum_add_distrib]; ring
    exact Hb.trans_eq HA
  rw [abs_of_nonneg Hnn]
  linarith [(abs_lt.mp ht).2,(abs_lt.mp hp).1,(abs_lt.mp hd).2]

lemma square_error_le {a v:ℕ→ℝ} (ha:∀ i,0≤a i ∧ a i≤1) (hv:∀ i,0≤v i ∧ v i≤1)
    (hsa:Summable a) (hsv:Summable v):
    Summable (fun i=>(a i-v i)^2) ∧ (∑' i,(a i-v i)^2)≤∑' i,|a i-v i|:=by
  have H:Summable (fun i=>|a i-v i|):=Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun i=>by rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg,abs_of_nonneg (ha i).1,abs_of_nonneg (hv i).1])) (hsa.add hsv)
  have h (i:ℕ):(a i-v i)^2≤|a i-v i|:=by
    have ha':|a i-v i|≤1:=abs_le.mpr ⟨by linarith [(ha i).1,(hv i).2],by linarith [(ha i).2,(hv i).1]⟩
    nlinarith [sq_abs (a i-v i),mul_nonneg (abs_nonneg (a i-v i)) (sub_nonneg.mpr ha')]
  exact ⟨Summable.of_nonneg_of_le (fun _=>sq_nonneg _) h H,(Summable.of_nonneg_of_le (fun _=>sq_nonneg _) h H).tsum_le_tsum h H⟩
end SplitLimit
