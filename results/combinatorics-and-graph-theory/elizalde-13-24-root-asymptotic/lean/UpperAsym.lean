import Optimize

set_option autoImplicit false
set_option maxHeartbeats 260000
noncomputable section
open Function Filter
open scoped Topology BigOperators
namespace Elizalde
local instance (p:Prop):Decidable p:=Classical.propDecidable p

lemma log_log_small :
    Tendsto (fun n:ℕ=>Real.log (Real.log (n:ℝ))/Real.log (n:ℝ)) atTop (𝓝 0):=by
  have hlog:Tendsto (fun n:ℕ=>Real.log (n:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact (Real.isLittleO_log_id_atTop.comp_tendsto hlog).tendsto_div_nhds_zero

lemma eventually_log_data (K:ℝ):
    ∀ᶠ n:ℕ in atTop,0<n ∧ 4≤Real.log (n:ℝ) ∧ 1≤Real.log (Real.log (n:ℝ)) ∧
      Real.log (n:ℝ)^2≤(n:ℝ) ∧
      (K+9+(27/2)*Real.log (Real.log (n:ℝ)))/Real.log (n:ℝ)≤1/4:=by
  have hlog:Tendsto (fun n:ℕ=>Real.log (n:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog:Tendsto (fun n:ℕ=>Real.log (Real.log (n:ℝ))) atTop atTop:=
    Real.tendsto_log_atTop.comp hlog
  have hsq:∀ᶠ n:ℕ in atTop,(Real.log (n:ℝ))^2≤(n:ℝ):=by
    have h:=(Real.isLittleO_pow_log_id_atTop (n:=2)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [h.bound (by norm_num:0<(1:ℝ))] with n hn
    change |Real.log (n:ℝ)^2|≤1*|(n:ℝ)| at hn
    rwa [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (Nat.cast_nonneg n),one_mul] at hn
  have hsmall:∀ᶠ n:ℕ in atTop,Real.log (Real.log (n:ℝ))/Real.log (n:ℝ)≤1/108:=
    log_log_small.eventually_le_const (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℕ),hlog.eventually_ge_atTop 4,hloglog.eventually_ge_atTop 1,
    hsq,hsmall,hlog.eventually_ge_atTop (8*(K+9))] with n hn hL hD hs hsm hk
  have hp:0<Real.log (n:ℝ):=by linarith
  refine ⟨by omega,hL,hD,hs,?_⟩
  apply (div_le_iff₀ hp).mpr
  have hh:=(div_le_iff₀ hp).mp hsm
  linarith

lemma err_nonneg {n:ℕ} (hL:4≤Real.log (n:ℝ))(hD:1≤Real.log (Real.log (n:ℝ))):0≤errTerm n:=by
  unfold errTerm
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (by linarith)) (by linarith)

lemma log_le_err {n:ℕ}(hL:4≤Real.log (n:ℝ))(hD:1≤Real.log (Real.log (n:ℝ)))
    (hsq:Real.log (n:ℝ)^2≤(n:ℝ)):Real.log (n:ℝ)≤errTerm n:=by
  unfold errTerm
  apply (le_div_iff₀ (by linarith)).mpr
  have H:=mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg n)
  nlinarith

lemma base_nonneg {n:ℕ}(hL:4≤Real.log (n:ℝ)):0≤baseTerm n:=by
  unfold baseTerm
  have h:=Real.log_le_sub_one_of_pos (show 0<Real.log (n:ℝ) by linarith)
  have he:0≤Real.log (2:ℝ):=Real.log_nonneg (by norm_num)
  have hh:0≤Real.log (n:ℝ)-Real.log (Real.log (n:ℝ))+(Real.log 2-1):=by linarith
  have hhh:=mul_nonneg (Nat.cast_nonneg n) hh
  nlinarith

lemma log_succ_bound {n:ℕ}(hn:0<n)(hL:4≤Real.log (n:ℝ)):
    Real.log ((n:ℝ)+1)≤2*Real.log (n:ℝ):=by
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hn1:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
  have hh:=Real.log_le_sub_one_of_pos (div_pos (show 0<(n:ℝ)+1 by positivity) hnR)
  rw [Real.log_div (by positivity) hnR.ne'] at hh
  have hq:((n:ℝ)+1)/(n:ℝ)≤2:=by
    apply (div_le_iff₀ hnR).mpr
    linarith
  linarith

lemma all_profiles_bounded {K:ℝ}(hK:0≤K)
    (hpair:∀ n d:ℕ,0<d→(n.choose (d+d):ℝ)*(Bcount d:ℝ)≤
      (n:ℝ)^(d+d)*Real.exp (K*d-(1/2)*(d:ℝ)*Real.log d))
    {n:ℕ}(hn:0<n)(hL:4≤Real.log (n:ℝ))(hD:1≤Real.log (Real.log (n:ℝ)))
    (hsq:Real.log (n:ℝ)^2≤(n:ℝ))
    (he4:(K+9+(27/2)*Real.log (Real.log (n:ℝ)))/Real.log (n:ℝ)≤1/4):
    ∀ m d:ℕ,(Fintype.card (Profile n m d):ℝ)≤Real.exp (baseTerm n+(4*(K+9)+68)*errTerm n):=by
  intro m d
  by_cases hd:d=0
  · subst d
    have hcard:(Fintype.card (Profile n m 0):ℝ)≤1:=by exact_mod_cast profile_zero_bound n m
    have he:0≤baseTerm n+(4*(K+9)+68)*errTerm n:=add_nonneg (base_nonneg hL)
      (mul_nonneg (by linarith) (err_nonneg hL hD))
    exact hcard.trans (by simpa using Real.exp_le_exp.mpr he)
  · have hd':0<d:=Nat.pos_of_ne_zero hd
    by_cases hposs:Possible n m d
    · exact (raw_profile_bound hpair hd' hposs.1 hposs.2.1).trans
        (Real.exp_le_exp.mpr ((raw_le_reduced hd' hposs.1 hposs.2.1 hposs.2.2).trans
          (reduced_exp_bound hK hn hd' hL hD hsq he4)))
    · rw [profile_empty hposs,Nat.cast_zero]
      exact Real.exp_nonneg _

theorem upper_log_bound (H:PairPrior):
    ∃ C:ℝ,0≤C ∧ ∀ᶠ n:ℕ in atTop,Real.log (A n:ℝ)≤baseTerm n+C*errTerm n:=by
  obtain ⟨K,hK,hpair⟩:=pair_scaled_bound H
  refine ⟨4*(K+9)+72,by linarith,?_⟩
  filter_upwards [eventually_log_data K] with n ⟨hn,hL,hD,hsq,he4⟩
  have hprof:=all_profiles_bounded hK hpair hn hL hD hsq he4
  let U:=baseTerm n+(4*(K+9)+68)*errTerm n
  have hsum:(A n:ℝ)≤∑ m:Fin (n+1),∑ d:Fin (n+1),(Fintype.card (Profile n m.val d.val):ℝ):=by
    exact_mod_cast A_le_sum_profiles n
  have htotal:(A n:ℝ)≤((n:ℝ)+1)^2*Real.exp U:=by
    calc
      _≤_:=hsum
      _≤∑ m:Fin (n+1),∑ d:Fin (n+1),Real.exp U:=by
        apply Finset.sum_le_sum
        intro m _
        apply Finset.sum_le_sum
        intro d _
        exact hprof m.val d.val
      _=_:=by simp [pow_two,nsmul_eq_mul]; ring
  have hApos:0<(A n:ℝ):=by exact_mod_cast A_pos n
  have hn1:0<(n:ℝ)+1:=by positivity
  have hlog:=Real.log_le_log hApos htotal
  rw [Real.log_mul (pow_ne_zero 2 hn1.ne') (Real.exp_pos U).ne',Real.log_pow,Real.log_exp] at hlog
  change _≤(2:ℝ)*Real.log ((n:ℝ)+1)+U at hlog
  have hh:=log_succ_bound hn hL
  have he:=log_le_err hL hD hsq
  dsimp [U] at hlog
  linarith

#print axioms upper_log_bound
end Elizalde
