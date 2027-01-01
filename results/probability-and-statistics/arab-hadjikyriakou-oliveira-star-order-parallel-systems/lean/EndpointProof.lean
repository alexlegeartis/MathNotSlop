import Endpoint
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Field
open Set Filter StarEndpoint
open scoped BigOperators Topology
namespace ExpStar
noncomputable section

lemma factor_zero (a:ℝ) : factor a 0=1 := by simp [factor,H]
def ratesProd {ι:Type*} [Fintype ι] (lam:ι→ℝ) : ℝ := ∏ i,lam i
def ratesSum {ι:Type*} [Fintype ι] (lam:ι→ℝ) : ℝ := ∑ i,lam i
def normalized {ι:Type*} [Fintype ι] (lam:ι→ℝ) (t:ℝ) : ℝ := ∏ i,factor (lam i) t
lemma ratesProd_pos {ι:Type*} [Fintype ι] {lam:ι→ℝ} (hl:PositiveRates lam) : 0<ratesProd lam :=
  Finset.prod_pos fun i _=>hl i
lemma ratesSum_pos {ι:Type*} [Fintype ι] [Nonempty ι] {lam:ι→ℝ} (hl:PositiveRates lam) : 0<ratesSum lam :=
  Finset.sum_pos (fun i _=>hl i) Finset.univ_nonempty
lemma normalized_zero {ι:Type*} [Fintype ι] (lam:ι→ℝ) : normalized lam 0=1 := by simp [normalized,factor_zero]
lemma normalized_deriv {ι:Type*} [Fintype ι] (lam:ι→ℝ) : HasDerivAt (normalized lam) (-ratesSum lam/2) 0 := by
  classical
  have H:=HasDerivAt.fun_finsetProd (u:=Finset.univ) (f:=fun i:ι=>factor (lam i)) (f':=fun i=>-lam i/2) (fun i _=>factor_deriv (lam i))
  change HasDerivAt (fun t=>∏ i,factor (lam i) t) _ 0
  simp only [factor_zero,Finset.prod_const_one,one_smul] at H
  rw [←Finset.sum_div,Finset.sum_neg_distrib] at H
  exact H
lemma cdf_factored {ι:Type*} [Fintype ι] {lam:ι→ℝ} (hl:PositiveRates lam) {t:ℝ} (ht:0<t) :
    cdf lam t=t^(Fintype.card ι)*ratesProd lam*normalized lam t := by
  have he:∀ i:ι,oneCDF (lam i) t=(t*lam i)*factor (lam i) t := by
    intro i
    rw [factor_eq (hl i) ht,oneCDF]
    field_simp [ht.ne',(hl i).ne']
  unfold cdf ratesProd normalized
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

def diffN {ι:Type*} [Fintype ι] (lam theta:ι→ℝ) (c t:ℝ) : ℝ :=
  ratesProd lam*normalized lam t-c^(Fintype.card ι)*ratesProd theta*normalized theta (c*t)
lemma diffN_zero {ι:Type*} [Fintype ι] (lam theta:ι→ℝ) (c:ℝ) :
    diffN lam theta c 0=ratesProd lam-c^(Fintype.card ι)*ratesProd theta := by simp [diffN,normalized_zero]
lemma diffN_eq {ι:Type*} [Fintype ι] {lam theta:ι→ℝ} (hl:PositiveRates lam) (hth:PositiveRates theta) {c t:ℝ} (hc:0<c) (ht:0<t) :
    cdf lam t-cdf theta (c*t)=t^(Fintype.card ι)*diffN lam theta c t := by
  rw [cdf_factored hl ht,cdf_factored hth (mul_pos hc ht),mul_pow,diffN]; ring
lemma diffN_deriv {ι:Type*} [Fintype ι] (lam theta:ι→ℝ) (c:ℝ) :
    HasDerivAt (diffN lam theta c) (ratesProd lam*(-ratesSum lam/2)-c^(Fintype.card ι)*ratesProd theta*((-ratesSum theta/2)*c)) 0 := by
  have h : HasDerivAt (normalized theta) (-ratesSum theta/2) (c*0) := by simpa using normalized_deriv theta
  have g : HasDerivAt (fun t:ℝ=>c*t) c 0 := by simpa using (hasDerivAt_id' (0:ℝ)).const_mul c
  have H := (normalized_deriv lam).const_mul (ratesProd lam) |>.sub ((h.comp 0 g).const_mul (c^(Fintype.card ι)*ratesProd theta))
  change HasDerivAt (fun t=>ratesProd lam*normalized lam t-c^(Fintype.card ι)*ratesProd theta*normalized theta (c*t)) _ 0
  simpa [Function.comp_def,Pi.sub_def] using H

/-- Small-time sign at a scale whose product of rates is not balanced. -/
lemma small_pos {ι:Type*} [Fintype ι] {lam theta:ι→ℝ} (hl:PositiveRates lam) (hth:PositiveRates theta) {c B:ℝ}
    (hc:0<c) (hB:0<B) (hprod:c^(Fintype.card ι)*ratesProd theta<ratesProd lam) :
    ∃ t:ℝ,0<t ∧ t<B ∧ cdf theta (c*t)<cdf lam t := by
  have H:0<diffN lam theta c 0:=by rw [diffN_zero]; linarith
  have L:∀ᶠ t in 𝓝 (0:ℝ),0<diffN lam theta c t:=(diffN_deriv lam theta c).continuousAt.eventually (lt_mem_nhds H)
  have L':∀ᶠ t in 𝓝[>] (0:ℝ),0<diffN lam theta c t:=L.filter_mono nhdsWithin_le_nhds
  let : (𝓝[>] (0:ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hp0:∀ᶠ t in 𝓝[>] (0:ℝ),0<t:=self_mem_nhdsWithin
  have hB':∀ᶠ t in 𝓝[>] (0:ℝ),t<B:=(gt_mem_nhds hB).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,⟨ht,hlt⟩,hp⟩:=((hp0.and hB').and L').exists
  refine ⟨t,ht,hlt,sub_pos.mp ?_⟩
  rw [diffN_eq hl hth hc ht]
  exact mul_pos (pow_pos ht _) hp
lemma small_neg {ι:Type*} [Fintype ι] {lam theta:ι→ℝ} (hl:PositiveRates lam) (hth:PositiveRates theta) {c B:ℝ}
    (hc:0<c) (hB:0<B) (hprod:ratesProd lam<c^(Fintype.card ι)*ratesProd theta) :
    ∃ t:ℝ,0<t ∧ t<B ∧ cdf lam t<cdf theta (c*t) := by
  have H:diffN lam theta c 0<0:=by rw [diffN_zero]; linarith
  have L:∀ᶠ t in 𝓝 (0:ℝ),diffN lam theta c t<0:=(diffN_deriv lam theta c).continuousAt.eventually (gt_mem_nhds H)
  have L':∀ᶠ t in 𝓝[>] (0:ℝ),diffN lam theta c t<0:=L.filter_mono nhdsWithin_le_nhds
  let : (𝓝[>] (0:ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hp0:∀ᶠ t in 𝓝[>] (0:ℝ),0<t:=self_mem_nhdsWithin
  have hB':∀ᶠ t in 𝓝[>] (0:ℝ),t<B:=(gt_mem_nhds hB).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,⟨ht,hlt⟩,hp⟩:=((hp0.and hB').and L').exists
  refine ⟨t,ht,hlt,sub_neg.mp ?_⟩
  rw [diffN_eq hl hth hc ht]
  exact mul_neg_of_pos_of_neg (pow_pos ht _) hp

lemma balanced_initial_pos {ι:Type*} [Fintype ι] [Nonempty ι] {lam theta:ι→ℝ} (hl:PositiveRates lam) (hth:PositiveRates theta)
    {c:ℝ} (hc:1<c) (hprod:ratesProd lam=c^(Fintype.card ι)*ratesProd theta) (hsum:ratesSum lam=ratesSum theta) :
    ∃ t:ℝ,0<t ∧ cdf theta (c*t)<cdf lam t := by
  let d:ℝ:=ratesProd lam*ratesSum lam*(c-1)/2
  have hd:0<d:=div_pos (mul_pos (mul_pos (ratesProd_pos hl) (ratesSum_pos hl)) (sub_pos.mpr hc)) (by norm_num)
  have Hder:HasDerivAt (diffN lam theta c) d 0:=by
    convert diffN_deriv lam theta c using 1
    dsimp [d]
    rw [←hprod,←hsum]; ring
  have hz:diffN lam theta c 0=0:=by rw [diffN_zero,hprod,sub_self]
  have H:=Hder.tendsto_slope_zero
  have H':Tendsto (fun t:ℝ=>t⁻¹*diffN lam theta c t) (𝓝[≠] (0:ℝ)) (𝓝 d):=by
    simpa [zero_add,hz,smul_eq_mul] using H
  have H'':∀ᶠ t in 𝓝[>] (0:ℝ),0<t⁻¹*diffN lam theta c t :=
    (H'.eventually (lt_mem_nhds hd)).filter_mono (nhdsWithin_mono _ (fun t ht=>ne_of_gt ht))
  let : (𝓝[>] (0:ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hp0:∀ᶠ t in 𝓝[>] (0:ℝ),0<t:=self_mem_nhdsWithin
  obtain ⟨t,ht,hp⟩:=(hp0.and H'').exists
  have ht':0<t:=ht
  have hD:0<diffN lam theta c t:=pos_of_mul_pos_right hp (inv_nonneg.mpr ht'.le)
  refine ⟨t,ht',sub_pos.mp ?_⟩
  rw [diffN_eq hl hth (zero_lt_one.trans hc) ht']
  exact mul_pos (pow_pos ht' _) hD

/-- Finite product survival bounds. -/
lemma prod_sub_lower {ι:Type*} (s:Finset ι) (f:ι→ℝ) (hf:∀ i∈s,0≤f i ∧ f i≤1) :
    1-∑ i∈s,f i≤∏ i∈s,(1-f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have hp:=hf i (Finset.mem_insert_self _ _)
    have hsum:0≤∑ j∈s,f j:=Finset.sum_nonneg fun j hj=>(hf j (Finset.mem_insert_of_mem hj)).1
    have H:=ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj))
    calc
      _ ≤ (1-f i)*(1-∑ j∈s,f j) := by nlinarith [mul_nonneg hp.1 hsum]
      _ ≤ _ :=mul_le_mul_of_nonneg_left H (sub_nonneg.mpr hp.2)
lemma cdf_upper_one {ι:Type*} [Fintype ι] {lam:ι→ℝ} (hl:PositiveRates lam) {t:ℝ} (ht:0<t) (i:ι) : cdf lam t≤1-Real.exp (-lam i*t) := by
  classical
  let s:Finset ι:=Finset.univ.erase i
  have H:∏ j∈s,oneCDF (lam j) t≤1:=by
    simpa using (Finset.prod_le_prod (s:=s) (f:=fun j=>oneCDF (lam j) t) (g:=fun _=>1) (fun j _=>(one_pos (hl j) ht).le) (fun j _=>(one_lt_one _ _).le))
  unfold cdf
  rw [←Finset.insert_erase (Finset.mem_univ i),Finset.prod_insert (Finset.notMem_erase _ _)]
  exact mul_le_of_le_one_right (one_pos (hl i) ht).le H
lemma cdf_lower_all {ι:Type*} [Fintype ι] {lam:ι→ℝ} (hl:PositiveRates lam) {t b:ℝ} (ht:0<t) (_hb:0<b) (hmin:∀ i,b≤lam i) :
    1-(Fintype.card ι:ℝ)*Real.exp (-b*t)≤cdf lam t := by
  have H:=prod_sub_lower (Finset.univ:Finset ι) (fun i=>Real.exp (-lam i*t)) (fun i _=>⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by nlinarith [hl i])⟩)
  have H2: (∑ i,Real.exp (-lam i*t))≤(Fintype.card ι:ℝ)*Real.exp (-b*t):=by
    have ht': ∀ i:ι,Real.exp (-lam i*t)≤Real.exp (-b*t):=fun i=>Real.exp_le_exp.mpr (by nlinarith [hmin i])
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>ht' i)
  exact (sub_le_sub_left H2 _).trans H

lemma large_neg {ι:Type*} [Fintype ι] {lam theta:ι→ℝ} (hl:PositiveRates lam) (hth:PositiveRates theta)
    {b c T:ℝ} (hc:0<c) (hb:0<b) (hmin:∀ i,b≤theta i) (i:ι) (hgap:lam i<c*b) (hT:0≤T) :
    ∃ t:ℝ,T<t ∧ cdf lam t<cdf theta (c*t) := by
  let gap:=c*b-lam i
  have hg:0<gap:=sub_pos.mpr hgap
  let t:ℝ:=T+((Fintype.card ι:ℝ)+1)/gap+1
  have htT:T<t:=by
    dsimp [t]
    have hP:0<((Fintype.card ι:ℝ)+1)/gap:=by positivity
    linarith
  have ht:0<t:=hT.trans_lt htT
  have hbig:(Fintype.card ι:ℝ)<gap*t:=by
    have H: gap*(T+((Fintype.card ι:ℝ)+1)/gap+1)=gap*T+(Fintype.card ι:ℝ)+1+gap:=by field_simp [hg.ne']; ring
    change (Fintype.card ι:ℝ)<gap*(T+((Fintype.card ι:ℝ)+1)/gap+1)
    rw [H]; nlinarith [mul_nonneg hg.le hT]
  have hE:(Fintype.card ι:ℝ)<Real.exp (gap*t):=hbig.trans_le (by linarith [Real.add_one_le_exp (gap*t)])
  have H:=mul_lt_mul_of_pos_right hE (Real.exp_pos (-b*(c*t)))
  rw [←Real.exp_add,show gap*t+ -b*(c*t) = -lam i*t by dsimp [gap]; ring] at H
  refine ⟨t,htT,?_⟩
  exact (cdf_upper_one hl ht i).trans_lt ((sub_lt_sub_left H _).trans_le (cdf_lower_all hth (mul_pos hc ht) hb hmin))

/-- Endpoint obstruction giving both failures of star-transform order. Its
proof uses the actual first-order normalized CDF expansion, but needs no
analytic inverse expansion. -/
theorem endpoint_incomparable {ι:Type*} [Fintype ι] [Nonempty ι] {lam theta:ι→ℝ}
    (hl:PositiveRates lam) (hth:PositiveRates theta) {c b:ℝ} (hc:1<c) (hb:0<b) (hmin:∀ i,b≤theta i)
    (i:ι) (hgap:lam i<c*b) (hprod:ratesProd lam=c^(Fintype.card ι)*ratesProd theta) (hsum:ratesSum lam=ratesSum theta) :
    ¬Star lam theta ∧ ¬Star theta lam := by
  obtain ⟨s,hs,hpos⟩:=balanced_initial_pos hl hth hc hprod hsum
  obtain ⟨t,hst,hneg⟩:=large_neg hl hth (zero_lt_one.trans hc) hb hmin i hgap hs.le
  refine ⟨nonstar_cross hl hth (zero_lt_one.trans hc) hs hst.le hpos.le hneg,?_⟩
  have Hcont:Continuous (fun d:ℝ=>cdf theta (d*s)):=(cdf_cont theta).comp (continuous_id.mul continuous_const)
  have Hd:∀ᶠ d in 𝓝[>] c,cdf theta (d*s)<cdf lam s:=(Hcont.continuousAt.eventually (gt_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds
  let : (𝓝[>] c).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hp0:∀ᶠ d in 𝓝[>] c,c<d:=self_mem_nhdsWithin
  obtain ⟨d,hd,hds⟩:=(hp0.and Hd).exists
  have hd':c<d:=hd
  have hdp:0<d:=zero_lt_one.trans (hc.trans hd')
  have hpow:c^(Fintype.card ι)<d^(Fintype.card ι):=pow_lt_pow_left₀ hd' (zero_lt_one.trans hc).le Fintype.card_ne_zero
  have Hprod:ratesProd lam<d^(Fintype.card ι)*ratesProd theta:=hprod.trans_lt (mul_lt_mul_of_pos_right hpow (ratesProd_pos hth))
  obtain ⟨r,hr,hrs,hrneg⟩:=small_neg hl hth hdp hs Hprod
  exact nonstar_reverse_cross hl hth hdp hr hrs.le hrneg.le hds
end
end ExpStar
