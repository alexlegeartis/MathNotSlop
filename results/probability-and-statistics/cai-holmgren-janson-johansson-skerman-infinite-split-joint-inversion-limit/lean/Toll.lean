import Weights
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section
open Filter Finset Set Real Metric
open scoped BigOperators Topology
namespace SplitLimit

def residual (ell:ℕ→ℝ) (γ c:ℝ) (n:ℕ):ℝ:=ell n/(n:ℝ)-γ*Real.log n-c
lemma residual_eq {ell:ℕ→ℝ} {γ c:ℝ} {n:ℕ} (hn:0<n):ell n=(n:ℝ)*(γ*Real.log n+c+residual ell γ c n):=by
  unfold residual; field_simp [show (n:ℝ)≠0 by positivity] <;> ring

def remainderSum (J:ℕ→ℕ) (m:ℕ) (r:ℕ→ℝ):ℝ:=∑ i∈occupied J m,weight J m i*r (count J m i)
lemma remainder_bound {J:ℕ→ℕ} {m:ℕ} {r:ℕ→ℝ} {M:ℝ} (hM:0≤M) (hr:∀ n,|r n|≤M):|remainderSum J m r|≤M:=by
  unfold remainderSum; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul,abs_of_nonneg (weight_nonneg ..)]
  calc
    _≤∑ i∈occupied J m,weight J m i*M:=sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hr _) (weight_nonneg ..))
    _=fraction m*M:=by rw [←sum_mul,weight_sum]
    _≤M:=by nlinarith [mul_le_mul_of_nonneg_right (fraction_le_one m) hM]

lemma remainder_limit {J:ℕ→ℕ} {v:ℕ→ℝ} (hv:∀ i,0≤v i) (hs:Summable v) (hv1:∑' i,v i=1)
    (hc:∀ i,Tendsto (fun m=>emp J m i) atTop (𝓝 (v i))) {r:ℕ→ℝ} {M:ℝ} (hM:0≤M)
    (hb:∀ n,|r n|≤M) (hr:Tendsto r atTop (𝓝 0)) : Tendsto (fun m=>remainderSum J m r) atTop (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr; intro ε hε
  obtain ⟨K,hK⟩:=eventually_atTop.mp (Metric.tendsto_nhds.mp hr (ε/4) (by positivity))
  have Hsm:=smallMass_limit hv hs hv1 hc K
  filter_upwards [Metric.tendsto_nhds.mp Hsm (ε/(4*(M+1))) (by positivity)] with m hsmall
  rw [Real.dist_eq,sub_zero] at hsmall ⊢
  have hsmall':smallMass J m K<ε/(4*(M+1)):=by rwa [abs_of_nonneg (smallMass_nonneg ..)] at hsmall
  unfold remainderSum
  have H0:=Finset.abs_sum_le_sum_abs (s:=occupied J m) (f:=fun i=>weight J m i*r (count J m i))
  have H1:∑ i∈occupied J m,|weight J m i*r (count J m i)|≤∑ i∈occupied J m,(if count J m i≤K then weight J m i*M else weight J m i*(ε/4)):=by
    apply sum_le_sum; intro i hi; rw [abs_mul,abs_of_nonneg (weight_nonneg ..)]; split_ifs with h
    · exact mul_le_mul_of_nonneg_left (hb _) (weight_nonneg ..)
    · have h':=hK _ (by omega : K≤count J m i); rw [Real.dist_eq,sub_zero] at h'; exact mul_le_mul_of_nonneg_left h'.le (weight_nonneg ..)
  have H2:∑ i∈occupied J m,(if count J m i≤K then weight J m i*M else weight J m i*(ε/4))≤smallMass J m K*M+fraction m*(ε/4):=by
    unfold smallMass; rw [Finset.sum_mul,←weight_sum J m,Finset.sum_mul,←sum_add_distrib]
    apply sum_le_sum; intro i hi; split_ifs <;> nlinarith [weight_nonneg J m i]
  have H3:smallMass J m K*M≤ε/4:=by
    have H4:smallMass J m K*(4*(M+1))<ε:=(lt_div_iff₀ (by positivity : 0<4*(M+1))).mp hsmall'
    nlinarith [smallMass_nonneg J m K]
  linarith [H0,H1,H2,H3,mul_le_mul_of_nonneg_right (fraction_le_one m) (show 0≤ε/4 by positivity)]

-- Index m is the number of draws, n=m+1 is the tree size.
def tollW (J:ℕ→ℕ) (m:ℕ) (ell:ℕ→ℝ):ℝ:=((m:ℝ)+(∑ i∈occupied J m,ell (count J m i))-ell (m+1))/((m:ℝ)+1)
def rank (m:ℕ) (u:ℝ):ℕ:=⌊((m:ℝ)+1)*u⌋₊
def tollY (m:ℕ) (u:ℝ):ℝ:=((rank m u:ℝ)-(m:ℝ)/2)/((m:ℝ)+1)
lemma tollY_abs {m:ℕ} {u:ℝ} (hu:0≤u ∧ u≤1):|tollY m u|≤1:=by
  have H: (rank m u:ℝ)≤((m:ℝ)+1)*u:=Nat.floor_le (mul_nonneg (by positivity) hu.1)
  have H0:0≤(rank m u:ℝ):=by positivity
  have H1: (rank m u:ℝ)≤(m:ℝ)+1:=H.trans (by nlinarith [mul_le_mul_of_nonneg_left hu.2 (by positivity : 0≤(m:ℝ)+1)])
  unfold tollY; apply abs_le.mpr; constructor
  · apply (le_div_iff₀ (by positivity : 0<(m:ℝ)+1)).mpr; linarith
  · apply (div_le_iff₀ (by positivity : 0<(m:ℝ)+1)).mpr; linarith
lemma inv_succ_limit:Tendsto (fun m:ℕ=>1/((m:ℝ)+1)) atTop (𝓝 0):=by
  have H:Tendsto (fun m:ℕ=>(m:ℝ)+1) atTop atTop:=by
    apply Filter.tendsto_atTop.2; intro b
    have H0:Tendsto (fun m:ℕ=>(m:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
    filter_upwards [H0.eventually (eventually_ge_atTop (b-1))] with m hm; linarith
  have H0:=H.inv_tendsto_atTop
  change Tendsto (fun m:ℕ=>((m:ℝ)+1)⁻¹) atTop (𝓝 0) at H0
  simpa [one_div] using H0
lemma tollY_limit {u:ℝ} (hu:0≤u ∧ u≤1):Tendsto (fun m=>tollY m u) atTop (𝓝 (u-1/2)):=by
  have H:Tendsto (fun m:ℕ=>(rank m u:ℝ)/((m:ℝ)+1)) atTop (𝓝 u):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ inv_succ_limit
    apply Eventually.of_forall; intro m; rw [Real.norm_eq_abs]
    have hb: (rank m u:ℝ)≤((m:ℝ)+1)*u:=Nat.floor_le (mul_nonneg (by positivity) hu.1)
    have hl:((m:ℝ)+1)*u<(rank m u:ℝ)+1:=Nat.lt_floor_add_one _
    apply abs_le.mpr; constructor
    · have H0:u-1/((m:ℝ)+1)≤(rank m u:ℝ)/((m:ℝ)+1):=by
        apply (le_div_iff₀ (by positivity : 0<(m:ℝ)+1)).mpr
        rw [sub_mul,div_mul_cancel₀ _ (by positivity)]; linarith
      linarith
    · have H0:(rank m u:ℝ)/((m:ℝ)+1)≤u:=(div_le_iff₀ (by positivity)).mpr (by linarith [hb])
      linarith [show 0≤1/((m:ℝ)+1) by positivity]
  have HH:=H.sub (fraction_limit.div_const 2)
  apply HH.congr; intro m; unfold tollY fraction; ring

lemma ent_mul {p c:ℝ} (hp:0<p) (hc:0<c):entTerm (c*p)=c*entTerm p-c*p*Real.log c:=by unfold entTerm; rw [Real.log_mul hc.ne' hp.ne']; ring
lemma entBound {x:ℝ} (hx:0≤x ∧ x≤1):0≤entTerm x ∧ entTerm x≤1:=by
  refine ⟨ent_nonneg hx.1 hx.2,?_⟩; by_cases h:x=0
  · simp [h]
  have hp:0<x:=lt_of_le_of_ne hx.1 (Ne.symm h)
  have H:=mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)) hx.1
  rw [Real.log_inv,sub_mul,inv_mul_cancel₀ h,one_mul] at H
  unfold entTerm; linarith
lemma finite_weight_entropy {J:ℕ→ℕ} {m:ℕ} (hm:0<m):
    ∑ i∈occupied J m,entTerm (weight J m i)=fraction m*empEntropy J m-fraction m*Real.log (fraction m):=by
  have hf:0<fraction m:=by unfold fraction; positivity
  simp_rw [weight_eq]
  rw [sum_congr rfl (fun i hi=>ent_mul (emp_pos hm hi) hf),sum_sub_distrib,←mul_sum]
  unfold empEntropy
  congr 1
  rw [←sum_mul,←mul_sum,emp_sum hm,mul_one]

lemma tollW_expand {J:ℕ→ℕ} {m:ℕ} (hm:0<m) (ell:ℕ→ℝ) (γ c:ℝ):
    tollW J m ell = fraction m-(c+γ*Real.log ((m:ℝ)+1))/((m:ℝ)+1)
      -γ*(fraction m*empEntropy J m-fraction m*Real.log (fraction m))
      +remainderSum J m (residual ell γ c)-residual ell γ c (m+1) :=by
  let n:ℝ:=(m:ℝ)+1
  have hn:0<n:=by unfold n; positivity
  have H (i:ℕ) (hi:i∈occupied J m):ell (count J m i)/n=
      weight J m i*(γ*Real.log n+c)+γ*(weight J m i*Real.log (weight J m i))+weight J m i*residual ell γ c (count J m i):=by
    have hp:0<count J m i:=(count_pos_iff ..).mpr hi
    have hpR:0<(count J m i:ℝ):=by exact_mod_cast hp
    rw [residual_eq (ell:=ell) (γ:=γ) (c:=c) hp]
    unfold weight; change (count J m i:ℝ)*(γ*Real.log (count J m i)+c+residual ell γ c (count J m i))/n=_
    rw [Real.log_div hpR.ne' hn.ne']; ring
  have HE:(∑ i∈occupied J m,ell (count J m i))/n=(fraction m)*(γ*Real.log n+c)-γ*(∑ i∈occupied J m,entTerm (weight J m i))+remainderSum J m (residual ell γ c):=by
    rw [Finset.sum_div,sum_congr rfl H,Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,weight_sum]
    unfold remainderSum entTerm; rw [Finset.sum_neg_distrib]; ring
  unfold tollW; change ((m:ℝ)+(∑ i∈occupied J m,ell (count J m i))-ell (m+1))/n=_
  rw [sub_div,add_div,HE,finite_weight_entropy hm,residual_eq (ell:=ell) (γ:=γ) (c:=c) (show 0<m+1 by omega)]
  have hnf:(↑(m+1):ℝ)=n:=by unfold n; push_cast; rfl
  rw [hnf,mul_div_cancel_left₀ _ hn.ne']
  unfold fraction n; field_simp [show (m:ℝ)+1≠0 by positivity] <;> ring

lemma log_div_succ_limit:Tendsto (fun m:ℕ=>Real.log ((m:ℝ)+1)/((m:ℝ)+1)) atTop (𝓝 0):=by
  have H:Tendsto (fun m:ℕ=>(m:ℝ)+1) atTop atTop:=by
    apply Filter.tendsto_atTop.2; intro b
    have H0:Tendsto (fun m:ℕ=>(m:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
    filter_upwards [H0.eventually (eventually_ge_atTop (b-1))] with m hm; linarith
  have HT:=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (Real.tendsto_log_atTop.comp H)
  apply HT.congr; intro m; simp only [Function.comp_def,pow_one,Real.exp_neg,Real.exp_log (by positivity : 0<(m:ℝ)+1),div_eq_mul_inv]
lemma tollW_limit {J:ℕ→ℕ} {v:ℕ→ℝ} (hv:∀ i,0≤v i) (hs:Summable v) (hv1:∑' i,v i=1)
    (hc:∀ i,Tendsto (fun m=>emp J m i) atTop (𝓝 (v i))) (he:Tendsto (empEntropy J) atTop (𝓝 (entropy v)))
    (ell:ℕ→ℝ) (γ c:ℝ) (hr:Tendsto (residual ell γ c) atTop (𝓝 0)) (M:ℝ) (hM:0≤M) (hbound:∀ n,|residual ell γ c n|≤M):
    Tendsto (fun m=>tollW J m ell) atTop (𝓝 (1-γ*entropy v)):=by
  have H1:=inv_succ_limit.const_mul c
  have H2:=log_div_succ_limit.const_mul γ
  have H3:Tendsto (fun m:ℕ=>(c+γ*Real.log ((m:ℝ)+1))/((m:ℝ)+1)) atTop (𝓝 0):=by
    have H:=H1.add H2; simp only [mul_zero,zero_add] at H
    apply H.congr; intro m; ring
  have Hlog:Tendsto (fun m=>fraction m*Real.log (fraction m)) atTop (𝓝 0):=by
    simpa [Function.comp_def] using Real.continuous_mul_log.continuousAt.tendsto.comp fraction_limit
  have H4:=(fraction_limit.mul he).sub Hlog
  have H5:=remainder_limit hv hs hv1 hc hM hbound hr
  have H6:=hr.comp (tendsto_add_atTop_nat 1)
  have H:=(((fraction_limit.sub H3).sub (H4.const_mul γ)).add H5).sub H6
  simp only [sub_zero,add_zero,one_mul] at H
  apply H.congr' _; filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact (tollW_expand hm ell γ c).symm
end SplitLimit
