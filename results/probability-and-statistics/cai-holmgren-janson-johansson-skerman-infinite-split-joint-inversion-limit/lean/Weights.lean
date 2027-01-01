import EmpLimit

noncomputable section
open Filter Finset Set Real Metric
open scoped BigOperators Topology
namespace SplitLimit

def fraction (m:ℕ):ℝ:=(m:ℝ)/((m:ℝ)+1)
def weight (J:ℕ→ℕ) (m i:ℕ):ℝ:=(count J m i:ℝ)/((m:ℝ)+1)
lemma fraction_nonneg (m:ℕ):0≤fraction m:=by unfold fraction; positivity
lemma fraction_le_one (m:ℕ):fraction m≤1:=by unfold fraction; exact (div_le_one (by positivity)).mpr (by linarith)
lemma fraction_lt_one (m:ℕ):fraction m<1:=by unfold fraction; exact (div_lt_one (by positivity)).mpr (by linarith)
lemma fraction_limit:Tendsto fraction atTop (𝓝 1):=by
  have H:Tendsto (fun m:ℕ=>(m:ℝ)+1) atTop atTop:=by
    apply Filter.tendsto_atTop.2; intro b
    have H0:Tendsto (fun m:ℕ=>(m:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
    filter_upwards [H0.eventually (eventually_ge_atTop (b-1))] with m hm; linarith
  have H1:=(tendsto_const_nhds (x:=(1:ℝ))).sub (H.inv_tendsto_atTop)
  have H2:Tendsto (fun m:ℕ=>1-((m:ℝ)+1)⁻¹) atTop (𝓝 1):=by simpa using H1
  apply H2.congr; intro m; unfold fraction; field_simp [show (m:ℝ)+1≠0 by positivity] <;> ring
lemma weight_eq (J:ℕ→ℕ) (m i:ℕ):weight J m i=fraction m*emp J m i:=by
  by_cases hm:m=0
  · simp [weight,fraction,emp,count,hm]
  unfold weight fraction emp; field_simp [show (m:ℝ)≠0 by positivity,show (m:ℝ)+1≠0 by positivity] <;> ring
lemma weight_nonneg (J:ℕ→ℕ) (m i:ℕ):0≤weight J m i:=by unfold weight; positivity
lemma weight_le_one (J:ℕ→ℕ) (m i:ℕ):weight J m i≤1:=by
  unfold weight; apply (div_le_one (by positivity)).mpr
  have H:(count J m i:ℝ)≤m:=by exact_mod_cast count_le J m i
  linarith
lemma weight_zero {J:ℕ→ℕ} {m i:ℕ} (hi:i∉occupied J m):weight J m i=0:=by rw [weight_eq,emp_zero hi,mul_zero]
lemma weight_sum (J:ℕ→ℕ) (m:ℕ):∑ i∈occupied J m,weight J m i=fraction m:=by
  unfold weight fraction; rw [←sum_div,←Nat.cast_sum,count_sum]
lemma weight_summable (J:ℕ→ℕ) (m:ℕ):Summable (weight J m):=summable_of_ne_finset_zero (s:=occupied J m) (fun _=>weight_zero)
lemma weight_tsum (J:ℕ→ℕ) (m:ℕ):∑' i,weight J m i=fraction m:=by rw [tsum_eq_sum (s:=occupied J m) (fun _=>weight_zero),weight_sum]
lemma weight_limit {J:ℕ→ℕ} {v:ℕ→ℝ} (hc:∀ i,Tendsto (fun m=>emp J m i) atTop (𝓝 (v i))) (i:ℕ):Tendsto (fun m=>weight J m i) atTop (𝓝 (v i)):=by
  have H:=fraction_limit.mul (hc i); simpa only [one_mul,Pi.mul_apply,←weight_eq] using H
lemma weight_l1 {J:ℕ→ℕ} {v:ℕ→ℝ} (hv:∀ i,0≤v i) (hs:Summable v) (hv1:∑' i,v i=1)
    (hc:∀ i,Tendsto (fun m=>emp J m i) atTop (𝓝 (v i))):
    Tendsto (fun m=>∑' i,|weight J m i-v i|) atTop (𝓝 0):=by
  apply l1_convergence (weight_nonneg J) hv (weight_summable J) hs _ (weight_limit hc)
  simpa only [weight_tsum,hv1] using fraction_limit
lemma mass_sq_le {v:ℕ→ℝ} (hv:∀ i,0≤v i ∧ v i≤1) (hs:Summable v):
    Summable (fun i=>v i^2) ∧ (∑' i,v i^2)≤∑' i,v i:=by
  have h (i:ℕ):v i^2≤v i:=by nlinarith [mul_nonneg (hv i).1 (sub_nonneg.mpr (hv i).2)]
  have HH:=Summable.of_nonneg_of_le (fun i=>sq_nonneg (v i)) h hs
  exact ⟨HH,HH.tsum_le_tsum h hs⟩
lemma weight_sq_limit {J:ℕ→ℕ} {v:ℕ→ℝ} (hv:∀ i,0≤v i ∧ v i≤1) (hs:Summable v) (hv1:∑' i,v i=1)
    (hc:∀ i,Tendsto (fun m=>emp J m i) atTop (𝓝 (v i))):
    Tendsto (fun m=>∑' i,(weight J m i-v i)^2) atTop (𝓝 0):=by
  apply squeeze_zero' (Eventually.of_forall (fun _=>tsum_nonneg (fun _=>sq_nonneg _))) _ (weight_l1 (fun i=>(hv i).1) hs hv1 hc)
  exact Eventually.of_forall (fun m=>(square_error_le (fun i=>⟨weight_nonneg ..,weight_le_one ..⟩) hv (weight_summable J m) hs).2)
lemma weight_mass_sq_limit {J:ℕ→ℕ} {v:ℕ→ℝ} (hv:∀ i,0≤v i ∧ v i≤1) (hs:Summable v) (hv1:∑' i,v i=1)
    (hc:∀ i,Tendsto (fun m=>emp J m i) atTop (𝓝 (v i))):
    Tendsto (fun m=>∑' i,weight J m i^2) atTop (𝓝 (∑' i,v i^2)):=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have H:= (weight_l1 (fun i=>(hv i).1) hs hv1 hc).const_mul 2
  simp only [mul_zero] at H
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ H
  apply Eventually.of_forall; intro m
  have hsa:Summable (fun i=>weight J m i^2):=(mass_sq_le (fun i=>⟨weight_nonneg ..,weight_le_one ..⟩) (weight_summable J m)).1
  have hsv:Summable (fun i=>v i^2):=(mass_sq_le hv hs).1
  rw [←hsa.tsum_sub hsv]
  have Habs:Summable (fun i=>|weight J m i-v i|):=Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun i=>by rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg,abs_of_nonneg (weight_nonneg ..),abs_of_nonneg (hv i).1])) ((weight_summable J m).add hs)
  have Hbd (i:ℕ):‖weight J m i^2-v i^2‖≤2*|weight J m i-v i|:=by
    rw [Real.norm_eq_abs,show weight J m i^2-v i^2=(weight J m i+v i)*(weight J m i-v i) by ring,abs_mul,abs_of_nonneg (by positivity [weight_nonneg J m i,(hv i).1])]
    exact mul_le_mul_of_nonneg_right (by linarith [weight_le_one J m i,(hv i).2]) (abs_nonneg _)
  have HS:=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) Hbd (Habs.mul_left 2)
  exact (norm_tsum_le_tsum_norm HS).trans ((HS.tsum_le_tsum Hbd (Habs.mul_left 2)).trans_eq (tsum_mul_left))

-- Fixed small subtree sizes have vanishing total weight. An arbitrary
-- finite prefix contributes at most K times its length divided by n.
def smallMass (J:ℕ→ℕ) (m K:ℕ):ℝ:=∑ i∈occupied J m,if count J m i≤K then weight J m i else 0
lemma smallMass_nonneg (J:ℕ→ℕ) (m K:ℕ):0≤smallMass J m K:=sum_nonneg (fun i _=>by split_ifs; exact weight_nonneg ..; exact le_rfl)
lemma smallMass_le (J:ℕ→ℕ) (m K L:ℕ):smallMass J m K≤(L:ℝ)*K/((m:ℝ)+1)+fraction m-∑ i∈range L,weight J m i:=by
  let s:=occupied J m ∪ range L
  let f:=fun i=>if count J m i≤K then weight J m i else 0
  have H1:smallMass J m K=∑ i∈s,f i:=by
    unfold smallMass; apply sum_subset (show occupied J m⊆s from subset_union_left); intro i _ hi; split_ifs; exact weight_zero hi; rfl
  have H2:(∑ i∈s,weight J m i)=fraction m:=by
    rw [←weight_sum J m]; symm; apply sum_subset (show occupied J m⊆s from subset_union_left); intro i _ hi; exact weight_zero hi
  have H3:∑ i∈s,f i≤∑ i∈s,(if i∈range L then (K:ℝ)/((m:ℝ)+1) else weight J m i):=by
    apply sum_le_sum; intro i hi; unfold f; split_ifs with h1 h2 h2
    · unfold weight; exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)
    · exact le_rfl
    · positivity
    · exact weight_nonneg ..
  have H4:(∑ i∈s,if i∈range L then (K:ℝ)/((m:ℝ)+1) else weight J m i)= (L:ℝ)*K/((m:ℝ)+1)+fraction m-∑ i∈range L,weight J m i:=by
    rw [sum_ite,filter_mem_eq_inter,filter_notMem_eq_sdiff]
    have he:s∩range L=range L:=inter_eq_right.mpr subset_union_right
    rw [he,sum_const,card_range,nsmul_eq_mul,←mul_div_assoc]
    have HH:=sum_sdiff (f:=weight J m) (show range L⊆s from subset_union_right)
    rw [H2] at HH; linarith
  exact H1.le.trans (H3.trans_eq H4)
lemma smallMass_limit {J:ℕ→ℕ} {v:ℕ→ℝ} (hv:∀ i,0≤v i) (hs:Summable v) (hv1:∑' i,v i=1)
    (hc:∀ i,Tendsto (fun m=>emp J m i) atTop (𝓝 (v i))) (K:ℕ):
    Tendsto (fun m=>smallMass J m K) atTop (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr; intro ε hε
  obtain ⟨L,hL⟩:=eventually_atTop.mp (Metric.tendsto_nhds.mp hs.hasSum.tendsto_sum_nat (ε/4) (by positivity))
  have hsum:1-∑ i∈range L,v i<ε/4:=by have H:=hL L le_rfl; rw [Real.dist_eq,hv1] at H; linarith [(abs_lt.mp H).1]
  have Hpre:Tendsto (fun m:ℕ=>∑ i∈range L,weight J m i) atTop (𝓝 (∑ i∈range L,v i)):=tendsto_finsetSum _ (fun i _=>weight_limit hc i)
  have Hdiv:Tendsto (fun m:ℕ=>(L:ℝ)*K/((m:ℝ)+1)) atTop (𝓝 0):=by
    have H:Tendsto (fun m:ℕ=>(m:ℝ)+1) atTop atTop:=by
      apply Filter.tendsto_atTop.2; intro b
      have H0:Tendsto (fun m:ℕ=>(m:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
      filter_upwards [H0.eventually (eventually_ge_atTop (b-1))] with m hm; linarith
    simpa [div_eq_mul_inv] using H.inv_tendsto_atTop.const_mul ((L:ℝ)*K)
  filter_upwards [Metric.tendsto_nhds.mp Hpre (ε/4) (by positivity),Metric.tendsto_nhds.mp Hdiv (ε/4) (by positivity)] with m hpre hdiv
  rw [Real.dist_eq] at hpre hdiv ⊢; simp only [sub_zero] at hdiv ⊢
  rw [abs_of_nonneg (smallMass_nonneg ..)]
  linarith [smallMass_le J m K L,fraction_le_one m,(abs_lt.mp hpre).1,(abs_lt.mp hdiv).2]
end SplitLimit
