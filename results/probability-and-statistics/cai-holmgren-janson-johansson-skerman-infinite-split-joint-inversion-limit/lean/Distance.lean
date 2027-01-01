import RootAnalysis
import Tail

noncomputable section
open Filter Finset Set Real MeasureTheory Metric
open scoped BigOperators Topology
namespace SplitLimit

def weightedDistance (d:ℕ→ℝ) (m:ℕ) (r:RootSpace):ℝ:=∑' i,(A m r i)^2*d (sizes m r i)^2
lemma weighted_eq_sum (d:ℕ→ℝ) (m:ℕ) (r:RootSpace):weightedDistance d m r=∑ i∈occupied (J r) m,(A m r i)^2*d (sizes m r i)^2:=by
  unfold weightedDistance; apply tsum_eq_sum; intro i hi; rw [show A m r i=0 from weight_zero hi]; simp
lemma weighted_nonneg (d:ℕ→ℝ) (m:ℕ) (r:RootSpace):0≤weightedDistance d m r:=tsum_nonneg (fun _=>by positivity)
lemma weighted_meas (d:ℕ→ℝ) (m:ℕ):Measurable (weightedDistance d m):=Measurable.tsum (fun i=>((meas_A m i).pow_const 2).mul (((measurable_of_countable d).comp (meas_sizes m i)).pow_const 2))
lemma weighted_le {d:ℕ→ℝ} {M:ℝ} (hd:∀ n,0≤d n) (hM:0≤M) {m:ℕ} (h:∀ j≤m,d j≤M) (r:RootSpace):weightedDistance d m r≤M^2*coeffEnergy (A m) r:=by
  rw [weighted_eq_sum]
  have he:coeffEnergy (A m) r=∑ i∈occupied (J r) m,A m r i^2:=by unfold coeffEnergy; apply tsum_eq_sum; intro i hi; rw [show A m r i=0 from weight_zero hi]; simp
  rw [he,Finset.mul_sum]
  apply sum_le_sum; intro i hi; rw [mul_comm (M^2)]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hd _) (h _ (count_le ..)) 2) (sq_nonneg _)
lemma weighted_integrable {a:ℝ} (R:RootData a) {d:ℕ→ℝ} (hd:∀ n,0≤d n) (m:ℕ):Integrable (weightedDistance d m) R.μ:=by
  let M:=∑ j∈range (m+1),d j
  have hM:0≤M:=sum_nonneg (fun _ _=>hd _)
  have h:∀ j≤m,d j≤M:=fun j hj=>single_le_sum (f:=d) (fun _ _=>hd _) (mem_range.mpr (Nat.lt_succ_of_le hj))
  apply ((coeff_A R m).energy_int.const_mul (M^2)).mono' (weighted_meas d m).aestronglyMeasurable
  exact Eventually.of_forall (fun r=>by rw [Real.norm_eq_abs,abs_of_nonneg (weighted_nonneg d m r)]; exact weighted_le hd hM h r)
lemma weighted_small {d:ℕ→ℝ} {M b:ℝ} (hd:∀ n,0≤d n) (hM:0≤M) (hb:0≤b) (h:∀ j,d j≤M) {K:ℕ} (ht:∀ j≥K,d j≤b) (m:ℕ) (r:RootSpace):
    weightedDistance d m r≤b^2*coeffEnergy (A m) r+M^2*(K:ℝ)/((m:ℝ)+1):=by
  rw [weighted_eq_sum]
  have he:coeffEnergy (A m) r=∑ i∈occupied (J r) m,A m r i^2:=by unfold coeffEnergy; apply tsum_eq_sum; intro i hi; rw [show A m r i=0 from weight_zero hi]; simp
  have H (i:ℕ):A m r i^2*d (sizes m r i)^2≤b^2*A m r i^2+(M^2*(K:ℝ)/((m:ℝ)+1))*A m r i:=by
    by_cases hK:K≤sizes m r i
    · have H0:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hd _) (ht _ hK) 2) (sq_nonneg (A m r i))
      nlinarith [mul_nonneg (show 0≤M^2*(K:ℝ)/((m:ℝ)+1) by positivity) (A_nonneg m r i)]
    · have hA:A m r i≤(K:ℝ)/((m:ℝ)+1):=div_le_div_of_nonneg_right (by exact_mod_cast (le_of_lt (lt_of_not_ge hK))) (by positivity)
      have H1:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hd (sizes m r i)) (h (sizes m r i)) 2) (sq_nonneg (A m r i))
      have H2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (A_nonneg m r i)) (sq_nonneg M)
      calc
        _ ≤ A m r i^2*M^2 := H1
        _ = A m r i*A m r i*M^2 := by ring
        _ ≤ (K:ℝ)/((m:ℝ)+1)*A m r i*M^2 := H2
        _ = (M^2*(K:ℝ)/((m:ℝ)+1))*A m r i := by ring
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (sq_nonneg b) (sq_nonneg _))
  have Hsum:=sum_le_sum (s:=occupied (J r) m) (fun i _=>H i)
  rw [sum_add_distrib,←mul_sum,←mul_sum,←he,show (∑ i∈occupied (J r) m,A m r i)=fraction m from weight_sum _ _] at Hsum
  exact Hsum.trans (by nlinarith [mul_le_mul_of_nonneg_left (fraction_le_one m) (show 0≤M^2*(K:ℝ)/((m:ℝ)+1) by positivity)])

-- Deterministic induction and tail argument for distances. It uses only
-- the actual finite sample weights, all sizes strictly less than m+1.
theorem distance_converges {a:ℝ} (R:RootData a) {d e:ℕ→ℝ} {κ:ℝ} (hk0:0≤κ) (hk:κ<1)
    (hκ:∀ m,(∫ r,coeffEnergy (A m) r ∂R.μ)≤κ^2) (hd:∀ n,0≤d n) (e0:∀ m,0≤e m)
    (el:Tendsto e atTop (𝓝 0))
    (rec:∀ m,d (m+1)≤Real.sqrt (∫ r,weightedDistance d m r ∂R.μ)+e m):Tendsto d atTop (𝓝 0):=by
  obtain ⟨E,hE,hEbound⟩:=bounded_of_zero_limit el
  let M:=max (d 0) (E/(1-κ))
  have hM:0≤M:=le_max_of_le_left (hd 0)
  have hM0:E≤(1-κ)*M:=by
    have H:= (div_le_iff₀ (sub_pos.mpr hk)).mp (le_max_right (d 0) (E/(1-κ)))
    nlinarith
  have dbound:∀ n,d n≤M:=by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih=>
      by_cases h:n=0
      · subst n; exact le_max_left ..
      obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero h
      have Hlow:∀ j≤m,d j≤M:=fun j hj=>ih j (by omega)
      have Hi:∫ r,weightedDistance d m r ∂R.μ≤M^2*(∫ r,coeffEnergy (A m) r ∂R.μ):=by
        refine (integral_mono (weighted_integrable R hd m) ((coeff_A R m).energy_int.const_mul _) (weighted_le hd hM Hlow)).trans_eq ?_
        exact integral_const_mul _ _
      have Hj:=Hi.trans (mul_le_mul_of_nonneg_left (hκ m) (sq_nonneg M))
      have Hsqrt:Real.sqrt (∫ r,weightedDistance d m r ∂R.μ)≤κ*M:=(Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
      linarith [rec m,(abs_le.mp (hEbound m)).2,Hsqrt]
  -- Small subtrees vanish uniformly; large subtrees obey any tail bound.
  apply tail_contract d hd M dbound κ hk
  intro K b hb Htail ε hε
  have HS (m:ℕ):∫ r,weightedDistance d m r ∂R.μ≤b^2*κ^2+M^2*(K:ℝ)/((m:ℝ)+1):=by
    have hi:=integrable_const (M^2*(K:ℝ)/((m:ℝ)+1)) (μ:=R.μ)
    have H:=integral_mono (weighted_integrable R hd m) (((coeff_A R m).energy_int.const_mul (b^2)).add hi) (weighted_small hd hM hb.le dbound Htail m)
    rw [integral_add' (((coeff_A R m).energy_int.const_mul (b^2))) hi,integral_const_mul,integral_const] at H
    simp only [probReal_univ,one_smul] at H
    exact H.trans (add_le_add (mul_le_mul_of_nonneg_left (hκ m) (sq_nonneg b)) le_rfl)
  have Hδ:Tendsto (fun m:ℕ=>M^2*(K:ℝ)/((m:ℝ)+1)) atTop (𝓝 0):=by
    have H:=inv_succ_limit.const_mul (M^2*(K:ℝ)); simpa [div_eq_mul_inv] using H
  have Hlim:Tendsto (fun m:ℕ=>Real.sqrt (b^2*κ^2+M^2*(K:ℝ)/((m:ℝ)+1))+e m) atTop (𝓝 (κ*b)):=by
    have HH:=Real.continuous_sqrt.continuousAt.tendsto.comp (Hδ.const_add (b^2*κ^2))
    have HT:=HH.add el
    simpa [Function.comp_def,show b^2*κ^2=(κ*b)^2 by ring,Real.sqrt_sq (show 0≤κ*b by positivity)] using HT
  have Hfinal:=Hlim.eventually (Iio_mem_nhds (show κ*b<κ*b+ε by linarith))
  obtain ⟨L,hL⟩:=eventually_atTop.mp Hfinal
  apply eventually_atTop.mpr; refine ⟨L+1,?_⟩
  intro n hn
  have Hn:n=(n-1)+1:=by omega
  rw [Hn]
  have H1: d ((n-1)+1)≤Real.sqrt (b^2*κ^2+M^2*(K:ℝ)/(((n-1:ℕ):ℝ)+1))+e (n-1):=(rec _).trans (add_le_add (Real.sqrt_le_sqrt (HS _)) le_rfl)
  exact H1.trans (hL _ (by omega)).le
end SplitLimit
