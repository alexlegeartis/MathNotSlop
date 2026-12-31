import Certificate
import Tail

namespace ST
open Set Filter
open scoped Topology BigOperators
noncomputable section

def W (t n : ℝ) : ℝ := n*(n^2-1)^2*Real.exp (-((n^2-1)*t))

theorem W_nonneg (t n : ℝ) (hn : 0≤n) : 0≤W t n := by unfold W; positivity

theorem W_summable {t : ℝ} (ht : 0<t) : Summable (fun k : ℕ=>W t (N k)) := by
  have he : (fun k : ℕ=>W t (N k)) =
    (fun k=> Real.exp t*(kpow 5 t k-2*kpow 3 t k+kpow 1 t k)) := by
    funext k
    unfold W kpow
    rw [show -(((N k)^2-1)*t)=t+(-(N k)^2*t) by ring,Real.exp_add]
    ring
  rw [he]
  exact (((kpow_summable 5 ht).sub ((kpow_summable 3 ht).mul_left 2)).add (kpow_summable 1 ht)).mul_left _

theorem W_sum {t : ℝ} (ht : 0<t) :
    (∑' k : ℕ, W t (N k)) = Real.exp t*(K 5 t-2*K 3 t+K 1 t) := by
  have he : (fun k : ℕ=>W t (N k)) =
    (fun k=> Real.exp t*(kpow 5 t k-2*kpow 3 t k+kpow 1 t k)) := by
    funext k
    unfold W kpow
    rw [show -(((N k)^2-1)*t)=t+(-(N k)^2*t) by ring,Real.exp_add]
    ring
  rw [he,tsum_mul_left,((kpow_summable 5 ht).sub ((kpow_summable 3 ht).mul_left 2)).tsum_add (kpow_summable 1 ht),
    (kpow_summable 5 ht).tsum_sub ((kpow_summable 3 ht).mul_left 2),tsum_mul_left]
  rfl

theorem W_curvature_bound {t : ℝ} (ht : 0<t) :
    curvature t≤-1/t^2+∑' k : ℕ, W t (N k) := by
  have hb : 0≤K 5 t-2*K 3 t+K 1 t := by
    have hh : 0≤∑' k : ℕ, W t (N k) := tsum_nonneg (fun k=>W_nonneg t (N k) (N_pos k).le)
    rw [W_sum ht] at hh
    exact nonneg_of_mul_nonneg_right hh (Real.exp_pos _)
  have hk : Real.exp (-t)≤K 1 t := by
    have h := (kpow_summable 1 ht).le_tsum 0 (fun k _=>(kpow_pos 1 t k).le)
    simpa [kpow,N,K] using h
  have hK : 0<K 1 t := K_pos 1 ht
  have he : 1≤Real.exp t*K 1 t := by
    have hh := mul_le_mul_of_nonneg_left hk (Real.exp_pos t).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
    exact hh
  have hdiv : (K 5 t-2*K 3 t+K 1 t)/K 1 t≤Real.exp t*(K 5 t-2*K 3 t+K 1 t) := by
    apply (div_le_iff₀ hK).2
    have hh := mul_le_mul_of_nonneg_left he hb
    simpa only [one_mul,mul_assoc,mul_left_comm,mul_comm] using hh
  rw [W_sum ht]
  exact (curvature_bound ht).trans (add_le_add_right hdiv _)

theorem large_finite_bound (n : ℕ) (hn : 2 ≤ n) :
    (25:ℝ)*(Scale:ℝ)*((36/25)*W (6/5) n) ≤ (largeTerm n:ℝ) := by
  have hn' : 2≤(n:ℝ) := by exact_mod_cast hn
  have hn2 : 1 ≤ n^2 := by nlinarith
  have he := E_upper ((n^2-1)*480)
  push_cast [Nat.cast_sub hn2] at he
  have hE : (Scale:ℝ)*Real.exp (-(((n:ℝ)^2-1)*(6/5)))≤(E ((n^2-1)*480):ℝ) := by
    convert he using 2 <;> try rfl
    norm_num [D]
    ring
  unfold largeTerm W
  push_cast [Nat.cast_sub hn2]
  have hh := mul_le_mul_of_nonneg_left hE (show 0≤36*(n:ℝ)*((n:ℝ)^2-1)^2 by positivity)
  nlinarith

theorem large_head :
    (36/25)*(W (6/5) 1+W (6/5) 2+W (6/5) 3+W (6/5) 4+W (6/5) 5)<73/100 := by
  have h₂ := large_finite_bound 2 le_rfl
  have h₃ := large_finite_bound 3 (by norm_num)
  have h₄ := large_finite_bound 4 (by norm_num)
  have h₅ := large_finite_bound 5 (by norm_num)
  have hcast : ((100*largeSum:ℕ):ℝ)<((73*25*Scale:ℕ):ℝ) := by exact_mod_cast large_certificate
  unfold largeSum at hcast
  push_cast at hcast
  have hW : W (6/5) 1=0 := by unfold W; norm_num
  rw [hW,zero_add]
  norm_num [Scale] at h₂ h₃ h₄ h₅ hcast
  linarith

theorem large_tail_term {n : ℝ} (hn : 6≤n) :
    (36/25)*W (6/5) n≤(6/5)*cap n := by
  have hn0 : 0≤n := by linarith
  have hsq : 0≤n^2-1 := by nlinarith
  have hpoly : n*(n^2-1)^2≤n^5 := by
    have hh := pow_le_pow_left₀ hsq (show n^2-1≤n^2 by linarith) 2
    have hh' := mul_le_mul_of_nonneg_left hh hn0
    nlinarith
  have he : Real.exp (-((n^2-1)*(6/5)))≤Real.exp (-((n^2-1)/2)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hh := mul_le_mul hpoly he (Real.exp_pos _).le (pow_nonneg hn0 _)
  unfold W cap
  nlinarith

theorem large_tail : (36/25)*(∑' k : ℕ, W (6/5) (N (k+5))) < (6/5)*(1/1000) := by
  have hs := (summable_nat_add_iff 5).2 (W_summable (by norm_num : (0:ℝ)<6/5))
  have hh : ∀ k : ℕ, (36/25)*W (6/5) (N (k+5))≤(6/5)*cap ((k:ℝ)+6) := by
    intro k
    rw [show N (k+5)=(k:ℝ)+6 by unfold N; push_cast; ring]
    exact large_tail_term (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have ht := Summable.tsum_le_tsum hh (hs.mul_left _) (cap_summable.mul_left _)
  simp_rw [tsum_mul_left] at ht
  exact ht.trans_lt (mul_lt_mul_of_pos_left cap_sum_bound (by norm_num : (0:ℝ)<6/5))

theorem large_total : (36/25)*(∑' k : ℕ, W (6/5) (N k))<1 := by
  have hs := (W_summable (by norm_num : (0:ℝ)<6/5)).sum_add_tsum_nat_add 5
  rw [← hs,mul_add]
  have hsum : ∑ i ∈ Finset.range 5, W (6/5) (N i) = W (6/5) 1+W (6/5) 2+W (6/5) 3+W (6/5) 4+W (6/5) 5 := by
    norm_num [Finset.sum_range_succ,N]
  rw [hsum]
  linarith [large_head,large_tail]

theorem large_scaled_ineq {t : ℝ} (ht : 6/5≤t) (k : ℕ) :
    t^2*W t (N k) ≤ (36/25)*W (6/5) (N k) := by
  by_cases hk : k=0
  · subst k; norm_num [N,W]
  · have hn : 2≤N k := by
      have hh : 1≤k := by omega
      have hh' : (1:ℝ)≤k := by exact_mod_cast hh
      unfold N
      linarith
    have hh := large_term ht hn
    have hmul := mul_le_mul_of_nonneg_left hh (show 0≤N k*(N k^2-1)^2 by positivity [N_pos k])
    unfold W
    simpa only [neg_mul,mul_neg,mul_assoc,mul_left_comm,mul_comm] using hmul

theorem curvature_large {t : ℝ} (ht : 6/5≤t) : curvature t<0 := by
  have ht' : 0<t := by linarith
  have h := W_curvature_bound ht'
  have he := Summable.tsum_le_tsum (large_scaled_ineq ht)
    ((W_summable ht').mul_left (t^2)) ((W_summable (by norm_num : (0:ℝ)<6/5)).mul_left (36/25))
  rw [tsum_mul_left,tsum_mul_left] at he
  have hprod := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  have heq : t^2*(-1/t^2+(∑' k : ℕ, W t (N k))) = -1+t^2*(∑' k : ℕ, W t (N k)) := by
    field_simp [ht'.ne']
  rw [heq] at hprod
  have hneg : t^2*curvature t<0 := by linarith [large_total]
  exact lt_of_not_ge (fun hh=>not_lt_of_ge (mul_nonneg (sq_nonneg t) hh) hneg)

end
end ST
