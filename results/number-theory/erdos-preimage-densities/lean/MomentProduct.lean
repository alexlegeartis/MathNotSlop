import MomentGrowth

open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem finite_square_reciprocal (s : Finset ℕ) (hs : ∀ p∈s, 2≤p) :
    (∑ p∈s, (1:ℝ)/(p:ℝ)^2) ≤ 1 := by
  let f (p : ℕ) : ℝ := if p<2 then 0 else 1/(p:ℝ)^2
  have H (M : ℕ) : (∑ p∈Finset.range (M+2), f p) ≤ 1-1/((M:ℝ)+1) := by
    induction M with
    | zero => norm_num [Finset.sum_range_succ,f]
    | succ M ih =>
      change (∑ p∈Finset.range (M+2+1), f p) ≤ _
      rw [Finset.sum_range_succ]
      simp only [f,show ¬ M+2<2 by omega,if_false,Nat.cast_succ]
      have h₁ : (0:ℝ)<(M:ℝ)+1 := by positivity
      have h₂ : (0:ℝ)<(M:ℝ)+2 := by positivity
      have h : (1:ℝ)/((M:ℝ)+2)^2 ≤ 1/((M:ℝ)+1)-1/((M:ℝ)+2) := by
        field_simp
        nlinarith
      have eq : (M:ℝ)+1+1=(M:ℝ)+2 := by ring
      rw [eq]
      linarith
  let M := s.sup id
  have hsub : s⊆Finset.range (M+2) := by
    intro x hx
    have H := Finset.le_sup (f:=id) hx
    change x≤M at H
    exact Finset.mem_range.mpr (by omega)
  calc
    _ = ∑ p∈s, f p := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [f,if_neg (not_lt_of_ge (hs p hp))]
    _ ≤ ∑ p∈Finset.range (M+2), f p := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (by intro i _ _;unfold f;split <;> positivity)
    _ ≤ _ := (H M).trans (sub_le_self _ (by positivity))

theorem unrestricted_product_uniform (s : Finset ℕ) (hs : ∀ p∈s, 2≤p) :
    ∏ p∈s, (1+(12:ℝ)/(p:ℝ)^2) ≤ Real.exp 12 := by
  calc
    _ ≤ ∏ p∈s, Real.exp ((12:ℝ)/(p:ℝ)^2) :=
      Finset.prod_le_prod (by intro i hi; positivity) (fun i _ => (add_comm (1:ℝ) (12/(i:ℝ)^2)).trans_le (Real.add_one_le_exp _))
    _ = Real.exp (∑ p∈s, (12:ℝ)/(p:ℝ)^2) := by rw [Real.exp_sum]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      simp_rw [show ∀ p:ℕ, (12:ℝ)/(p:ℝ)^2=12*(1/(p:ℝ)^2) by intro; ring]
      rw [←Finset.mul_sum]
      linarith [finite_square_reciprocal s hs]

noncomputable def smallProfileWeight (j p : ℕ) : ℝ :=
    ((max 1 (j.factorization p):ℕ):ℝ)^2 * (if p∣j then (1:ℝ)+12/p else 1)

theorem small_profile_sq_uniform (s : Finset ℕ) (hs : ∀ p∈s, p.Prime)
    (j : ℕ) (hj : 0<j) :
    (∏ p∈s, smallProfileWeight j p)^2 ≤ (112:ℝ)^128*j := by
  let A (p : ℕ) : ℝ := if p<64 then 112^2 else 1
  let B (p : ℕ) : ℝ := (p:ℝ)^(j.factorization p)
  have he (p : ℕ) (hp : p∈s) : (smallProfileWeight j p)^2≤ A p * B p := by
    have H := hs p hp
    by_cases h : p∣j
    · have hpos : 1≤j.factorization p :=
        (H.pow_dvd_iff_le_factorization hj.ne').mp (by simpa using h)
      simp only [smallProfileWeight,if_pos h,max_eq_right hpos]
      by_cases hsmall : p<64
      · simpa [A,B,hsmall] using small_weight_sq_bound p (j.factorization p) H.two_le hpos
      · simpa [A,B,hsmall] using large_weight_sq_bound p (j.factorization p) (by omega) hpos
    · have hF : j.factorization p=0 := by
        by_contra hn
        have hf : 1≤j.factorization p := Nat.pos_of_ne_zero hn
        exact h (by simpa using (H.pow_dvd_iff_le_factorization hj.ne').mpr hf)
      simp only [smallProfileWeight,hF,if_neg h,max_zero,Nat.cast_one,one_pow,mul_one,B,pow_zero]
      unfold A
      split <;> norm_num
  have hA : (∏ p∈s, A p)≤(112:ℝ)^128 := by
    change (∏ p∈s, if p<64 then (112:ℝ)^2 else 1)≤_
    rw [←Finset.prod_filter,Finset.prod_const]
    have hcard : (s.filter fun p=>p<64).card≤64 := by
      simpa using Finset.card_le_card (show s.filter (fun p=>p<64)⊆Finset.range 64 from
        fun p hp=>Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
    rw [←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hB : (∏ p∈s, B p)≤j := by
    have eq : (∏ p∈s, B p) = ∏ p∈s∩j.primeFactors, B p := by
      symm
      apply Finset.prod_subset Finset.inter_subset_left
      intro p hp hpnot
      have H : p∉j.primeFactors := fun h=>hpnot (Finset.mem_inter.mpr ⟨hp,h⟩)
      have H' : p ∉ j.factorization.support := H
      simp [B,Finsupp.notMem_support_iff.mp H']
    rw [eq]
    calc
      _ ≤ ∏ p∈j.primeFactors, B p := by
        apply Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
        · intro i hi; dsimp[B]; positivity
        · intro i hi _
          have H : 1 ≤ i := (Nat.prime_of_mem_primeFactors hi).one_lt.le
          exact one_le_pow₀ (by exact_mod_cast H)
      _ = _ := by
        dsimp [B]
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization hj.ne').symm
  rw [←Finset.prod_pow]
  calc
    _ ≤ ∏ p∈s, A p * B p := Finset.prod_le_prod (by intro i hi; positivity) he
    _ = (∏ p∈s,A p)*(∏ p∈s,B p) := Finset.prod_mul_distrib
    _ ≤ _ := mul_le_mul hA hB (by dsimp[B];positivity) (by positivity)

#print axioms unrestricted_product_uniform
#print axioms small_profile_sq_uniform
end ErdosMultiplicity
