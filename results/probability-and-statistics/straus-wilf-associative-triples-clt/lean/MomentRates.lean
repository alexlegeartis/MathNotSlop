import Normalize
import PartitionSize

noncomputable section
open Finset
open scoped BigOperators
namespace StrausWilf

/-- A common bound for finitely many cumulants, retaining the exact
power k-2 of the small factor. Constants depend only on r. -/
theorem common_bound (law:UniformCylinderLaw)(cl:CumulantLaws)(br:BrockwellVarianceLaw)
    (r:ℕ):
    ∃ K:ℝ,1≤K ∧ ∀ n:ℕ,100≤n → ∀ k:ℕ,2≤k→k≤r →
      |cumulant (Z n) k|≤K*(1/(n:ℝ))^(k-2) := by
  classical
  have H (k:ℕ) : ∃ C:ℝ,0≤C ∧ ∀ n:ℕ,100≤n→ 2≤k→
      |cumulant (Z n) k|≤C*(1/(n:ℝ))^(k-2) := by
    by_cases hk:3≤k
    · obtain ⟨C,hC,h⟩:=normalized_cumulant_bound law cl br k hk
      exact ⟨C,hC,fun n hn _=>h n hn⟩
    · refine ⟨1,by norm_num,?_⟩
      intro n hn hk2
      have he:k=2:=by omega
      subst k
      simp [normalized_second cl br hn]
  let C:ℕ→ℝ:=fun k=>Classical.choose (H k)
  have hC (k:ℕ):0≤C k ∧ ∀ n:ℕ,100≤n→2≤k→
      |cumulant (Z n) k|≤C k*(1/(n:ℝ))^(k-2) := Classical.choose_spec (H k)
  let K:=1+∑ k∈range (r+1),C k
  have hK:1≤K:=by
    unfold K
    have hsum:0≤∑ k∈range (r+1),C k:=sum_nonneg (fun k _=>(hC k).1)
    linarith
  refine ⟨K,hK,?_⟩
  intro n hn k hk hkr
  have hck:C k≤K:=by
    have hh:=single_le_sum (f:=C) (fun a _=>(hC a).1) (mem_range.mpr (by omega):k∈range (r+1))
    unfold K
    linarith
  exact ((hC k).2 n hn hk).trans (mul_le_mul_of_nonneg_right hck (by positivity))

lemma allpair_product (cl:CumulantLaws)(br:BrockwellVarianceLaw)
    {n:ℕ}(hn:100≤n){r:ℕ}(P:Finset (Finset (Fin r)))(hp:Pairing P):
    (∏ B∈P,cumulant (Z n) B.card)=1 := by
  apply prod_eq_one
  intro B hB
  rw [hp B hB,normalized_second cl br hn]

lemma singleton_product (cl:CumulantLaws){n:ℕ}(hn:0<n){r:ℕ}
    (P:Finset (Finset (Fin r)))(hs:∃ B∈P,B.card=1):
    (∏ B∈P,cumulant (Z n) B.card)=0 := by
  obtain ⟨B,hB,hc⟩:=hs
  exact prod_eq_zero hB (by rw [hc,normalized_first cl hn])

lemma nonpair_product_bound (cl:CumulantLaws)(br:BrockwellVarianceLaw)
    {n:ℕ}(hn:100≤n){r:ℕ}(P:Finset (Finset (Fin r)))(hp:IsPartition P)
    (hnpair:¬Pairing P)(K:ℝ)(hK:1≤K)
    (hbound:∀ k:ℕ,2≤k→k≤r→|cumulant (Z n) k|≤K*(1/(n:ℝ))^(k-2)):
    |∏ B∈P,cumulant (Z n) B.card|≤K^r*(1/(n:ℝ))^(if Odd r then 1 else 2) := by
  classical
  have hK0:0≤K:=by linarith
  by_cases hs:∃ B∈P,B.card=1
  · rw [singleton_product cl (by omega) P hs,abs_zero]
    positivity
  · have hb (B:Finset (Fin r))(hB:B∈P):2≤B.card := by
      have hp0:=card_pos.mpr (hp.1 B hB)
      have hh:B.card≠1:=fun h=>hs ⟨B,hB,h⟩
      omega
    have hex:=nonpair_excess P hp hb hnpair
    have hcard:=partition_card_le P hp
    have hn0:0<(n:ℝ):=by positivity
    have hh : (100:ℝ)≤n := by exact_mod_cast hn
    have hp1:1/(n:ℝ)≤1:=(div_le_iff₀ hn0).mpr (by linarith)
    rw [abs_prod]
    calc
      _ ≤ ∏ B∈P,K*(1/(n:ℝ))^(B.card-2) := by
        apply prod_le_prod
        · intro B hB; positivity
        · intro B hB
          exact hbound B.card (hb B hB) (by simpa using block_le_total B)
      _ = K^P.card*(1/(n:ℝ))^(∑ B∈P,(B.card-2)) := by
        rw [prod_mul_distrib,prod_const,prod_pow_eq_pow_sum]
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hK hcard)
        (pow_le_pow_of_le_one (by positivity) hp1 hex) (by positivity) (by positivity)

/-- Every fixed centered standardized moment with its full stated
parity-dependent saving; exact Gaussian pairing contribution. -/
theorem standardized_moment_rates (law:UniformCylinderLaw)(cl:CumulantLaws)(br:BrockwellVarianceLaw)
    (r:ℕ) :
    ∃ C:ℝ,0≤C ∧ ∀ n:ℕ,100≤n →
    |moment (Z n) r-gaussianMoment r|≤C*(1/(n:ℝ))^(if Odd r then 1 else 2) := by
  classical
  obtain ⟨K,hK,hCommon⟩:=common_bound law cl br r
  let C:ℝ:=(partitions (Fin r)).card*K^r
  have hK0:0≤K:=by linarith
  refine ⟨C,by unfold C; positivity,?_⟩
  intro n hn
  haveI : Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
  have hm:=cl.moment_formula (Table n) (Z n) r
  have hg : gaussianMoment r=∑ P∈partitions (Fin r),if Pairing P then (1:ℝ) else 0 := by
    unfold gaussianMoment
    simp [sum_filter]
  rw [hm,hg,←sum_sub_distrib]
  calc
    _ ≤ ∑ P∈partitions (Fin r),|(∏ B∈P,cumulant (Z n) B.card)-(if Pairing P then 1 else 0)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _P∈partitions (Fin r),K^r*(1/(n:ℝ))^(if Odd r then 1 else 2) := by
      apply sum_le_sum
      intro P hP
      have hp:IsPartition P:=(mem_filter.mp hP).2
      by_cases hpair:Pairing P
      · rw [allpair_product cl br hn P hpair,if_pos hpair,sub_self,abs_zero]
        positivity
      · rw [if_neg hpair,sub_zero]
        exact nonpair_product_bound cl br hn P hp hpair K hK (hCommon n hn)
    _ = _ := by simp [C,nsmul_eq_mul,mul_assoc]

theorem odd_moment_rate (law:UniformCylinderLaw)(cl:CumulantLaws)(br:BrockwellVarianceLaw)
    (r:ℕ)(hr:Odd r):
    ∃ C:ℝ,0≤C ∧ ∀ n:ℕ,100≤n→|moment (Z n) r|≤C/(n:ℝ) := by
  obtain ⟨C,hC,h⟩:=standardized_moment_rates law cl br r
  refine ⟨C,hC,?_⟩
  intro n hn
  simpa [hr,odd_gaussian_zero hr,div_eq_mul_inv] using h n hn

theorem even_moment_rate (law:UniformCylinderLaw)(cl:CumulantLaws)(br:BrockwellVarianceLaw)
    (r:ℕ)(hr:Even r):
    ∃ C:ℝ,0≤C ∧ ∀ n:ℕ,100≤n→
    |moment (Z n) r-gaussianMoment r|≤C/(n:ℝ)^2 := by
  have hnodd:¬Odd r:=Nat.not_odd_iff_even.mpr hr
  obtain ⟨C,hC,h⟩:=standardized_moment_rates law cl br r
  refine ⟨C,hC,?_⟩
  intro n hn
  simpa [hnodd,div_eq_mul_inv,inv_pow] using h n hn

#print axioms standardized_moment_rates
#print axioms odd_moment_rate
#print axioms even_moment_rate
end StrausWilf
