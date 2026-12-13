import MomentProduct
import MomentEulerEndpoint

open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

noncomputable def auxMomentConstant (L P : ℕ) : ℝ :=
    ∏ p ∈ (L.primeFactors.filter (fun p=>P<p)),
      ((L.factorization p:ℝ)^2+4*(L.factorization p:ℝ)+2)

noncomputable def fullMomentConstant (L P : ℕ) : ℝ :=
    Real.exp 12 * (112:ℝ)^64 * auxMomentConstant L P

theorem uniform_euler_moment (T L a j P : ℕ) (hT : 0<T) (hL : 0<L) (hLT : L∣T)
    (hj : 0<j)
    (ha : ∀ p∈L.primeFactors, p≤P → p^(L.factorization p)∣a) :
    (∏ p : T.primeFactors, ∑ c : Fin (T.factorization p.1),
      eulerFactor L (a-j+(j-a)) p.1 (fromChoice c.1)) ≤
      fullMomentConstant L P * Real.sqrt j := by
  let S := T.primeFactors
  let f (p : ℕ) := ∑ c : Fin (T.factorization p), eulerFactor L (a-j+(j-a)) p (fromChoice c.1)
  let S0 := S.filter fun p=>L.factorization p=0
  let Spos := S.filter fun p=>¬ L.factorization p=0
  let S1 := Spos.filter fun p=>p≤P
  let S2 := Spos.filter fun p=>¬ p≤P
  have hp (p : ℕ) (hh : p∈S) := Nat.prime_of_mem_primeFactors hh
  have hnon (p : ℕ) : 0≤f p := Finset.sum_nonneg fun c _ => eulerFactor_nonneg _ _ _ _
  have hmat (p : ℕ) : L.factorization p≤T.factorization p :=
    (Nat.factorization_le_iff_dvd hL.ne' hT.ne').2 hLT p
  have hprimeL {p : ℕ} (h : L.factorization p≠0) : p∈L.primeFactors :=
    Finsupp.mem_support_iff.mpr h
  have H0 : (∏ p∈S0, f p)≤Real.exp 12 := by
    refine (Finset.prod_le_prod (fun i _ => hnon i) ?_).trans (unrestricted_product_uniform S0 ?_)
    · intro i hi
      obtain ⟨hiS,hb⟩ := Finset.mem_filter.mp hi
      have hm : 1≤T.factorization i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hiS)
      exact local_sum_unrestricted L _ i _ (hp i hiS).two_le hm hb
    · intro i hi
      exact (hp i (Finset.mem_filter.mp hi).1).two_le
  have H1 : (∏ p∈S1, f p)≤(112:ℝ)^64*Real.sqrt j := by
    refine (Finset.prod_le_prod (g := smallProfileWeight j) (fun i _ => hnon i) ?_).trans ?_
    · intro i hi
      obtain ⟨hpos,hP⟩ := Finset.mem_filter.mp hi
      obtain ⟨hiS,hb⟩ := Finset.mem_filter.mp hpos
      exact local_sum_small_forced L a j i _ (hp i hiS) hj
        (Nat.pos_of_ne_zero hb) (hmat i) (ha i (hprimeL hb) hP)
    · apply (sq_le_sq₀ ?_ (by positivity)).mp
      · rw [mul_pow,←pow_mul,Real.sq_sqrt (by positivity)]
        exact small_profile_sq_uniform S1 (fun i hi => hp i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1) j hj
      · apply Finset.prod_nonneg
        intro i hi
        unfold smallProfileWeight
        split <;> positivity
  have H2 : (∏ p∈S2, f p)≤auxMomentConstant L P := by
    let W (p : ℕ) := (L.factorization p:ℝ)^2+4*(L.factorization p:ℝ)+2
    have Hsub : S2⊆L.primeFactors.filter (fun p=>P<p) := by
      intro i hi
      obtain ⟨hpos,hP⟩ := Finset.mem_filter.mp hi
      obtain ⟨_,hb⟩ := Finset.mem_filter.mp hpos
      exact Finset.mem_filter.mpr ⟨hprimeL hb,lt_of_not_ge hP⟩
    have hW (i : ℕ) : 1 ≤ W i := by
      unfold W
      have hn : (0:ℝ) ≤ L.factorization i := by positivity
      nlinarith
    refine (Finset.prod_le_prod (g := W) (fun i _ => hnon i) ?_).trans
      (Finset.prod_le_prod_of_subset_of_one_le Hsub (by intro i hi; unfold W; positivity)
        (fun i _ _ => hW i))
    intro i hi
    obtain ⟨hpos,_⟩ := Finset.mem_filter.mp hi
    obtain ⟨hiS,hb⟩ := Finset.mem_filter.mp hpos
    have H := local_sum_conditioned L (a-j+(j-a)) i _ (hp i hiS).two_le (Nat.pos_of_ne_zero hb) (hmat i)
    apply H.trans
    unfold W
    have hpi : (2:ℝ) ≤ i := by exact_mod_cast (hp i hiS).two_le
    have hpi0 : (0:ℝ) < i := by linarith
    have hdiv : 4*(2*(L.factorization i:ℝ)+1)/(i:ℝ)≤4*(L.factorization i:ℝ)+2 := by
      apply (div_le_iff₀ hpi0).mpr
      have hB : (0:ℝ)≤L.factorization i := by positivity
      nlinarith
    linarith
  change (∏ p : S, f p.1)≤_
  rw [←Finset.attach_eq_univ]
  rw [Finset.prod_attach S f]
  have e0 : (∏ p∈S0,f p)*(∏ p∈Spos,f p)=(∏ p∈S,f p) :=
    Finset.prod_filter_mul_prod_filter_not S (fun p=>L.factorization p=0) _
  have e1 : (∏ p∈S1,f p)*(∏ p∈S2,f p)=(∏ p∈Spos,f p) :=
    Finset.prod_filter_mul_prod_filter_not Spos (fun p=>p≤P) _
  rw [←e0,←e1]
  have h2n : (0:ℝ)≤∏ p∈S2, f p := Finset.prod_nonneg (fun i _=>hnon i)
  have han : 0≤auxMomentConstant L P := by unfold auxMomentConstant; positivity
  have hg := mul_le_mul H1 H2 h2n (by positivity)
  have hgn : (0:ℝ)≤(∏ p∈S1, f p)*(∏ p∈S2, f p) := by
    exact mul_nonneg (Finset.prod_nonneg (fun i _=>hnon i)) h2n
  calc
    _ ≤ Real.exp 12 * (((112:ℝ)^64*Real.sqrt j)*auxMomentConstant L P) :=
      mul_le_mul H0 hg hgn (by positivity)
    _ = _ := by unfold fullMomentConstant; ring

theorem conditional_cut_moment_uniform (D L a j P : ℕ) (hL : 0<L) (hLT : L∣D.factorial)
    (hj : 0<j) (hjT : j≤D.factorial)
    (ha : ∀ p∈L.primeFactors, p≤P → p^(L.factorization p)∣a) :
    let T := D.factorial
    let U := (Finset.range T).filter fun y => y ≡ a [MOD L]
    (L:ℝ) * (∑ y∈U, (divisorProfile D (y+T-j):ℝ)^2) ≤ (T:ℝ) *
      (fullMomentConstant L P * Real.sqrt j) :=
  (conditional_cut_moment_euler D L a j hL hLT hjT).trans
    (mul_le_mul_of_nonneg_left (uniform_euler_moment _ L a j P (Nat.factorial_pos D) hL hLT hj ha) (by positivity))

#print axioms conditional_cut_moment_uniform
end ErdosMultiplicity
