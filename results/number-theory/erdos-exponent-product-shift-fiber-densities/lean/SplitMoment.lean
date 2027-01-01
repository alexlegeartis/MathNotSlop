import Event

open Finset Nat
open scoped BigOperators
namespace ErdosShift

noncomputable def privateConst (s : ℕ) (Q : Finset ℕ) (L : ℕ→ℕ) : ℝ :=
    ∏ q∈Q, J s*(L q:ℝ)^s

theorem privateConst_nonneg (s : ℕ) (Q : Finset ℕ) (L : ℕ→ℕ) :
    0≤privateConst s Q L := by
  unfold privateConst
  exact Finset.prod_nonneg fun q _=>mul_nonneg (J_nonneg _) (by positivity)

theorem privateConst_pos (s : ℕ) (Q : Finset ℕ) (L : ℕ→ℕ) (hL : ∀ q∈Q,0<L q) :
    0<privateConst s Q L := by
  unfold privateConst
  exact Finset.prod_pos fun q hq=>mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (J_ge_one _))
    (pow_pos (by exact_mod_cast hL q hq) _)

theorem exponent_factor_bound (s k : ℕ) (T : Finset ℕ) :
    (∏ p∈T,(f (k.factorization p):ℝ)^s) ≤ (d0 k:ℝ)^s := by
  have h₁ : ∏ p∈T,(f (k.factorization p):ℝ)^s ≤
      ∏ p∈T∪k.primeFactors,(f (k.factorization p):ℝ)^s := by
    apply Finset.prod_le_prod_of_subset_of_one_le Finset.subset_union_left
    · intro p hp
      positivity
    · intro p hp hn
      have hf : 1≤(f (k.factorization p):ℝ) := by exact_mod_cast (show 1≤f (k.factorization p) from le_max_left _ _)
      exact one_le_pow₀ hf
  have h₂ : (∏ p∈k.primeFactors,(f (k.factorization p):ℝ)^s) =
      ∏ p∈T∪k.primeFactors,(f (k.factorization p):ℝ)^s := by
    apply Finset.prod_subset Finset.subset_union_right
    intro p hp hnot
    rw [← Nat.support_factorization] at hnot
    simp [Finsupp.notMem_support_iff.mp hnot,f]
  rw [← h₂] at h₁
  simpa [d0,Nat.cast_prod,← Finset.prod_pow] using h₁

theorem unassigned_product (s k B : ℕ) (S : Finset ℕ) (T : Finset ℕ) (L r : ℕ→ℕ)
    (hp : ∀ p∈T,p.Prime) :
    (∏ p∈T\S, localMean s p (extLen S L p) (r p) k B) ≤ boundC s := by
  calc
    _ ≤ ∏ p∈T\S,Real.exp (C s/(p:ℝ)^2) := by
      apply Finset.prod_le_prod
      · intro p _
        exact localMean_nonneg _ _ _ _ _ _
      · intro p hp'
        obtain ⟨hT,hS⟩ := Finset.mem_sdiff.mp hp'
        simpa [extLen,hS] using localMean_unassigned s p (r p) k B (hp p hT).two_le
    _ = Real.exp (∑ p∈T\S,C s/(p:ℝ)^2) := by rw [Real.exp_sum]
    _ ≤ _ := by
      unfold boundC
      apply Real.exp_le_exp.mpr
      simp_rw [div_eq_mul_inv,← inv_pow,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (S2_summable.sum_le_tsum _ (fun p _=> by positivity)) (C_nonneg s)

theorem split_product_bound (s k B : ℕ) (S0 Q T : Finset ℕ) (L r : ℕ→ℕ)
    (hd : Disjoint S0 Q) (hST : S0∪Q⊆T) (hp : ∀ p∈T,p.Prime) (hL : ∀ q∈Q,0<L q)
    (c : ℝ) (hc : 0≤c)
    (hsmall : ∀ p∈S0,localMean s p (L p) (r p) k B ≤ c*(f (k.factorization p):ℝ)^s) :
    (∏ p∈T,localMean s p (extLen (S0∪Q) L p) (r p) k B) ≤
      boundC s*privateConst s Q L*c^S0.card*(d0 k:ℝ)^s := by
  let G (p : ℕ) := localMean s p (extLen (S0∪Q) L p) (r p) k B
  have hG0 (p : ℕ) : 0≤G p := localMean_nonneg _ _ _ _ _ _
  have h₀ : (∏ p∈T, G p) = (∏ p∈T\(S0∪Q),G p)*(∏ p∈S0,G p)*(∏ p∈Q,G p) := by
    rw [← Finset.prod_sdiff hST (f:=G),Finset.prod_union hd]
    ring
  have h₁ : (∏ p∈T\(S0∪Q), G p) ≤ boundC s := unassigned_product s k B _ _ _ _ hp
  have h₂ : (∏ p∈S0,G p) ≤ c^S0.card*(d0 k:ℝ)^s := by
    calc
      _ ≤ ∏ p∈S0,c*(f (k.factorization p):ℝ)^s := by
        apply Finset.prod_le_prod (fun p _=>hG0 p)
        intro p hp'
        have hh : p∈S0∪Q := Finset.mem_union_left _ hp'
        simpa [G,extLen,hp'] using hsmall p hp'
      _ = c^S0.card*(∏ p∈S0,(f (k.factorization p):ℝ)^s) := by
        rw [Finset.prod_mul_distrib,Finset.prod_const]
      _ ≤ _ := mul_le_mul_of_nonneg_left (exponent_factor_bound s k S0) (by positivity)
  have h₃ : (∏ p∈Q,G p) ≤ privateConst s Q L := by
    unfold privateConst
    apply Finset.prod_le_prod (fun p _=>hG0 p)
    intro q hq
    have hh : q∈S0∪Q := Finset.mem_union_right _ hq
    simpa [G,extLen,hq] using localMean_assigned s q (L q) (r q) k B (hp q (hST hh)).two_le (hL q hq)
  change (∏ p∈T,G p) ≤ _
  rw [h₀]
  have ha := mul_le_mul h₁ h₂ (Finset.prod_nonneg (fun p _=>hG0 p)) (boundC_pos _).le
  have hb := mul_le_mul ha h₃ (Finset.prod_nonneg (fun p _=>hG0 p))
    (mul_nonneg (boundC_pos _).le (by positivity))
  calc
    _ ≤ (boundC s*(c^S0.card*(d0 k:ℝ)^s))*privateConst s Q L := hb
    _ = _ := by ring

theorem d0_six {k : ℕ} (hk : 0<k) : (d0 k:ℝ)^6 ≤ (k:ℝ)^4 := by
  have h : (d0 k:ℝ)^3≤(k:ℝ)^2 := by exact_mod_cast d0_cube hk.ne'
  have := pow_le_pow_left₀ (by positivity : 0≤(d0 k:ℝ)^3) h 2
  simpa only [← pow_mul] using this

theorem gamma_split_bound (P A : ℕ) (Q : Finset ℕ) (L r : ℕ→ℕ)
    (hA : 0<A) (hQ : ∀ q∈Q,q.Prime ∧ P<q ∧ 0<L q)
    (hL : ∀ p∈primeSet P,L p=A) (hr : ∀ p∈primeSet P,r p=0)
    (hp : ∀ p∈primeSet P∪Q,p.Prime) (k : ℕ) (hk : 0<k) :
    gamma (primeSet P∪Q) L r hp k ≤
      eventMass (primeSet P∪Q) L * (boundC 6*privateConst 6 Q L) *
        (if k<2^A then 1 else J 6^(primeSet P).card) / (k:ℝ)^2 := by
  let c : ℝ := if k<2^A then 1 else J 6
  have hc : 0≤c := by
    unfold c
    split
    · norm_num
    · exact J_nonneg _
  have hdis : Disjoint (primeSet P) Q := Finset.disjoint_left.mpr fun p hp' hq=>
    (not_lt_of_ge (mem_primeSet.mp hp').1) (hQ p hq).2.1
  have hγ := gamma_bound (primeSet P∪Q) L r hp k 6 hk
    (boundC 6*privateConst 6 Q L*c^(primeSet P).card*(d0 k:ℝ)^6) (by
      intro P' B hS
      apply split_product_bound 6 k B _ _ _ _ _ hdis hS (fun p h=> (mem_primeSet.mp h).2)
        (fun q hq=>(hQ q hq).2.2) c hc
      intro p hp'
      rw [hL p hp',hr p hp']
      have hprime := (mem_primeSet.mp hp').2
      by_cases h : k<2^A
      · have hv : k.factorization p<A := by
          by_contra! hval
          have hd := (hprime.pow_dvd_iff_le_factorization hk.ne').mpr hval
          have hge := Nat.le_of_dvd hk hd
          have hle : 2^A≤p^A := Nat.pow_le_pow_left hprime.two_le _
          omega
        simpa [c,h] using localMean_fixed_zero 6 p A k B hprime hk.ne' hv
      · simpa [c,h] using localMean_zero_bound 6 p A k B hprime hk.ne' hA)
  have hρ := eventMass_pos (primeSet P∪Q) L hp
  have hpriv := privateConst_nonneg 6 Q L
  have hb : 0≤eventMass (primeSet P∪Q) L*(boundC 6*privateConst 6 Q L)*c^(primeSet P).card :=
    mul_nonneg (mul_nonneg hρ.le (mul_nonneg (boundC_pos _).le hpriv)) (by positivity)
  apply hγ.trans
  calc
    _ = (eventMass (primeSet P∪Q) L*(boundC 6*privateConst 6 Q L)*c^(primeSet P).card) *
        ((d0 k:ℝ)^6/(k:ℝ)^6) := by ring
    _ ≤ (eventMass (primeSet P∪Q) L*(boundC 6*privateConst 6 Q L)*c^(primeSet P).card) *
        ((k:ℝ)^4/(k:ℝ)^6) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (d0_six hk) (by positivity)) hb
    _ = _ := by
      have hcast : (k:ℝ)≠0 := by positivity
      have he : c^(primeSet P).card = (if k<2^A then 1 else J 6^(primeSet P).card) := by
        unfold c; split <;> simp
      rw [he]
      field_simp

#print axioms gamma_split_bound
end ErdosShift
