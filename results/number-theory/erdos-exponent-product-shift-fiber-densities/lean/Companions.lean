import Positive

open Finset Nat Filter
open scoped BigOperators Topology
namespace ErdosShift

theorem R_le (m : ℕ) : R m≤m := by
  unfold R fibre
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem R_tail (s K X : ℕ) :
    freq X (fun m=>K<R m) ≤ boundC s/(K+1:ℝ)^s := by
  apply (freq_mono X (Q:=fun m=>late m K) (by
    intro m hm hmX h
    by_contra! hnot
    have := trunc_le_K m K
    rw [← no_late_eq hnot] at this
    omega)).trans
  exact late_freq_bound _ _ _

theorem beta_tail (s K : ℕ) :
    1-∑ i∈range (K+1),beta i ≤ boundC s/(K+1:ℝ)^s := by
  have ht : Tendsto (fun X => ∑ i∈range (K+1),freq X (fun m=>R m=i)) atTop
      (𝓝 (∑ i∈range (K+1),beta i)) := tendsto_finset_sum _ (fun i _=>beta_density i)
  apply le_of_tendsto (tendsto_const_nhds.sub ht)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with X hX
  rw [← freq_Rle_sum]
  have hc := freq_complement X hX (fun m=>R m≤K)
  have he : freq X (fun m=>¬R m≤K) = freq X (fun m=>K<R m) := by
    congr 1; funext m; exact propext (not_le)
  rw [he] at hc
  linarith [R_tail s K X]

noncomputable def empiricalCoeff (s X i : ℕ) : ℝ := (i:ℝ)^s*freq X (fun m=>R m=i)
noncomputable def limitingCoeff (s i : ℕ) : ℝ := (i:ℝ)^s*beta i
noncomputable def momentBound (s i : ℕ) : ℝ := boundC (s+2)*(i:ℝ)⁻¹^2+ind (i=0)

theorem momentBound_nonneg (s i : ℕ) : 0≤momentBound s i := by
  unfold momentBound
  exact add_nonneg (by have := boundC_pos (s+2); positivity) (ind_nonneg _)

theorem empiricalCoeff_nonneg (s X i : ℕ) : 0≤empiricalCoeff s X i :=
  mul_nonneg (by positivity) (freq_nonneg _ _)
theorem limitingCoeff_nonneg (s i : ℕ) : 0≤limitingCoeff s i :=
  mul_nonneg (by positivity) (beta_nonneg _)

theorem empiricalCoeff_bound (s X i : ℕ) : empiricalCoeff s X i≤momentBound s i := by
  by_cases hi : i=0
  · subst i
    unfold empiricalCoeff momentBound
    rw [ind_eq_one rfl]
    norm_num
    have h := freq_le_one X (fun m=>R m=0)
    cases s <;> simpa using h
  · have hip : 0 < i := Nat.pos_of_ne_zero hi
    let j := i-1
    have he : j+1=i := by dsimp [j]; omega
    have h₀ : freq X (fun m=>R m=i) ≤ boundC (s+2)/(i:ℝ)^(s+2) := by
      have hh := (freq_mono X (P:=fun m=>R m=i) (Q:=fun m=>j<R m) (fun m hm hmX heq=>by omega)).trans (R_tail (s+2) j X)
      have hcast : (j:ℝ)+1=(i:ℝ) := by exact_mod_cast he
      rw [hcast] at hh
      exact hh
    unfold empiricalCoeff momentBound
    rw [ind_eq_zero hi,add_zero]
    calc
      _ ≤ (i:ℝ)^s*(boundC (s+2)/(i:ℝ)^(s+2)) := mul_le_mul_of_nonneg_left h₀ (by positivity)
      _ = _ := by
        rw [pow_add,inv_pow]
        have hcast : (i:ℝ)≠0 := by positivity
        field_simp

theorem momentBound_summable (s : ℕ) : Summable (momentBound s) := by
  have h₁ := S2_summable.mul_left (boundC (s+2))
  have h₂ : Summable (fun i : ℕ => ind (i=0)) := by
    classical
    apply summable_of_ne_finset_zero (s:={0})
    intro i hi
    exact ind_eq_zero (by simpa using hi)
  exact h₁.add h₂

theorem coeff_tendsto (s i : ℕ) :
    Tendsto (fun X=>empiricalCoeff s X i) atTop (𝓝 (limitingCoeff s i)) :=
  (beta_density i).const_mul ((i:ℝ)^s)

theorem limitingCoeff_bound (s i : ℕ) : limitingCoeff s i≤momentBound s i :=
  le_of_tendsto (coeff_tendsto s i) (Eventually.of_forall fun X=>empiricalCoeff_bound s X i)

theorem empiricalCoeff_summable (s X : ℕ) : Summable (empiricalCoeff s X) :=
  Summable.of_nonneg_of_le (empiricalCoeff_nonneg s X) (empiricalCoeff_bound s X) (momentBound_summable s)

theorem limitingCoeff_summable (s : ℕ) : Summable (limitingCoeff s) :=
  Summable.of_nonneg_of_le (limitingCoeff_nonneg s) (limitingCoeff_bound s) (momentBound_summable s)

theorem emp_coeff_eq (s X : ℕ) :
    avg X (fun m=>(R m:ℝ)^s) = ∑' i,empiricalCoeff s X i := by
  have hs : ∀ i∉range (X+1),empiricalCoeff s X i=0 := by
    intro i hi
    unfold empiricalCoeff
    have hz : freq X (fun m=>R m=i)=0 := by
      unfold freq avg
      rw [Finset.sum_eq_zero]
      · simp
      · intro n hn
        apply ind_eq_zero
        intro he
        have := R_le (n+1)
        have := Finset.mem_range.mp hn
        have hh : X < i := by simpa [not_lt] using hi
        omega
    rw [hz,mul_zero]
  rw [tsum_eq_sum hs]
  simp_rw [empiricalCoeff,freq,← avg_mul,← avg_sum]
  unfold avg
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  symm
  have hR : R (n+1)∈range (X+1) := Finset.mem_range.mpr (by have := R_le (n+1); have := Finset.mem_range.mp hn; omega)
  change (∑ i∈range (X+1), (i:ℝ)^s*ind (R (n+1)=i)) = (R (n+1):ℝ)^s
  rw [Finset.sum_eq_single (R (n+1))]
  · rw [ind_eq_one rfl,mul_one]
  · intro j hj hne
    rw [ind_eq_zero (by exact fun h => hne h.symm),mul_zero]
  · intro hnot
    exact (hnot hR).elim

-- Elementary nonnegative dominated-series convergence via finite partial sums.
set_option maxHeartbeats 1000000 in
theorem moment_limit (s : ℕ) :
    Tendsto (fun X=>avg X (fun m=>(R m:ℝ)^s)) atTop (𝓝 (∑' i,limitingCoeff s i)) := by
  simp_rw [emp_coeff_eq]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let b := momentBound s
  have hb := momentBound_summable s
  have hbs := hb.hasSum.tendsto_sum_nat
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp hbs (ε/4) (by positivity)
  have hK' := hK K le_rfl
  have htail : (∑' i,b i)-∑ i∈range K,b i < ε/4 := by
    rw [Real.dist_eq,abs_sub_comm] at hK'
    exact (le_abs_self _).trans_lt hK'
  have hg := limitingCoeff_summable s
  let U : Set ℕ := (↑(range K):Set ℕ)ᶜ
  have hbsub : Summable (fun i : U => b i.val) := hb.subtype U
  have hgbsub : Summable (fun i : U => limitingCoeff s i.val) := hg.subtype U
  have hbsplit : (∑ i∈range K,b i)+(∑' i : U,b i.val) = ∑' i,b i := hb.sum_add_tsum_subtype_compl (range K)
  have hgsplit : (∑ i∈range K,limitingCoeff s i)+(∑' i : U,limitingCoeff s i.val) = ∑' i,limitingCoeff s i := hg.sum_add_tsum_subtype_compl (range K)
  have hgle : (∑' i:U,limitingCoeff s i.val) ≤ ∑' i:U,b i.val :=
    hgbsub.tsum_le_tsum (fun i=>limitingCoeff_bound s i.val) hbsub
  have htail_g : (∑' i,limitingCoeff s i)-∑ i∈range K,limitingCoeff s i ≤
      (∑' i,b i)-∑ i∈range K,b i := by linarith
  have htail_f (X : ℕ) : (∑' i,empiricalCoeff s X i)-∑ i∈range K,empiricalCoeff s X i ≤
      (∑' i,b i)-∑ i∈range K,b i := by
    have hf := empiricalCoeff_summable s X
    have hfsub : Summable (fun i : U=>empiricalCoeff s X i.val) := hf.subtype U
    have hfsplit : (∑ i∈range K,empiricalCoeff s X i)+(∑' i:U,empiricalCoeff s X i.val) =
        ∑' i,empiricalCoeff s X i := hf.sum_add_tsum_subtype_compl (range K)
    have hfle : (∑' i:U,empiricalCoeff s X i.val) ≤ ∑' i:U,b i.val :=
      hfsub.tsum_le_tsum (fun i=>empiricalCoeff_bound s X i.val) hbsub
    linarith
  have hfinite : Tendsto (fun X=>∑ i∈range K,empiricalCoeff s X i) atTop
      (𝓝 (∑ i∈range K,limitingCoeff s i)) := tendsto_finset_sum _ (fun i _=>coeff_tendsto s i)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hfinite (ε/2) (by positivity)
  refine ⟨N,fun X hX=>?_⟩
  have hs := hN X hX
  rw [Real.dist_eq] at hs ⊢
  have hs' := abs_lt.mp hs
  have hfg := (empiricalCoeff_summable s X).sum_le_tsum (range K) (fun i _=>empiricalCoeff_nonneg s X i)
  have hgg := hg.sum_le_tsum (range K) (fun i _=>limitingCoeff_nonneg s i)
  apply abs_lt.mpr
  constructor <;> linarith [htail_f X,htail_g,htail,hfg,hgg,hs'.1,hs'.2]

theorem R_eq_sample_shift {X m : ℕ} (hm : 0<m) (hmX : m≤X) :
    R m = (sample X (fun n=>shift n=m)).card := by
  classical
  unfold R
  apply Finset.card_bij (fun n _=>n-1)
  · intro n hn
    rw [mem_fibre] at hn
    rw [mem_sample]
    exact ⟨by omega,by simpa [show n-1+1=n by omega] using hn.2.2⟩
  · intro a ha b hb he
    rw [mem_fibre] at ha hb
    omega
  · intro n hn
    rw [mem_sample] at hn
    refine ⟨n+1,?_,by omega⟩
    rw [mem_fibre]
    have := shift_lt (n+1)
    exact ⟨by omega,by omega,hn.2⟩

theorem sample_card_sum (X : ℕ) (P : ℕ→Prop) :
    ((sample X P).card:ℝ) = ∑ n∈range X, ind (P (n+1)) := by
  classical
  unfold sample ind
  rw [← Finset.sum_filter,Finset.sum_const]
  simp

theorem avgR_is_imagefreq (X : ℕ) :
    avg X (fun m=>(R m:ℝ)) = freq X (fun n=>shift n≤X) := by
  classical
  unfold avg freq
  congr 1
  have he (m : ℕ) (hm : m∈range X) :
      (R (m+1):ℝ) = ∑ n∈range X,ind (shift (n+1)=m+1) := by
    rw [R_eq_sample_shift (by omega) (by simpa using hm)]
    exact sample_card_sum X (fun n=>shift n=m+1)
  rw [Finset.sum_congr rfl he,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  change (∑ m∈range X,ind (shift (n+1)=m+1)) = ind (shift (n+1)≤X)
  by_cases h : shift (n+1)≤X
  · rw [ind_eq_one h]
    have hh := shift_lt (n+1)
    rw [Finset.sum_eq_single (shift (n+1)-1)]
    · rw [ind_eq_one (by omega)]
    · intro m hm hne
      rw [ind_eq_zero (by omega)]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · rw [ind_eq_zero h]
    apply Finset.sum_eq_zero
    intro m hm
    rw [ind_eq_zero (by have := Finset.mem_range.mp hm; omega)]

theorem freq_last (X K : ℕ) : freq X (fun n=>X<n+K) ≤ (K:ℝ)/(X:ℝ) := by
  classical
  rw [freq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (sample X (fun n=>X<n+K)).card ≤ (range K).card := by
    apply Finset.card_le_card_of_injOn (fun n=>X-(n+1))
    · intro n hn
      simp only [Finset.mem_coe,mem_sample,Finset.mem_range] at hn ⊢
      omega
    · intro a ha b hb he
      simp only [Finset.mem_coe,mem_sample] at ha hb
      change X-(a+1)=X-(b+1) at he
      omega
  simpa using (show (((sample X (fun n=>X<n+K)).card:ℕ):ℝ)≤((range K).card:ℝ) by exact_mod_cast hc)

theorem avgR_mean_one : Tendsto (fun X=>avg X (fun m=>(R m:ℝ))) atTop (𝓝 1) := by
  simp_rw [avgR_is_imagefreq]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (boundC 1/(ε/2))
  have ht : boundC 1/(K+1:ℝ)<ε/2 := by
    apply (div_lt_iff₀ (by positivity : 0<(K+1:ℝ))).mpr
    have := (div_lt_iff₀ (by positivity : 0<ε/2)).mp hK
    nlinarith
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (tendsto_const_div_atTop_nhds_zero_nat (K:ℝ)) (ε/2) (by positivity)
  refine ⟨max N 1,fun X hX=>?_⟩
  have hX0 : 0<X := by have := le_max_right N 1; omega
  have hc := freq_complement X hX0 (fun n=>shift n≤X)
  have hbad : freq X (fun n=>¬shift n≤X) ≤ (K:ℝ)/(X:ℝ)+boundC 1/(K+1:ℝ) := by
    apply (freq_mono X (Q:=fun n=>X<n+K ∨ K<d0 n) (by intro n hn hm hh; unfold shift at hh; omega)).trans
    exact (freq_union _ _ _).trans (_root_.add_le_add (freq_last X K) (by simpa using tail_freq 1 K X))
  have he := hN X ((le_max_left N 1).trans hX)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at he
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (freq_le_one X _))]
  linarith

theorem beta_mean_one : (∑' i : ℕ,(i:ℝ)*beta i)=1 := by
  have ht := moment_limit 1
  simp only [limitingCoeff,pow_one] at ht
  exact tendsto_nhds_unique ht avgR_mean_one

#print axioms moment_limit
#print axioms beta_mean_one
end ErdosShift
