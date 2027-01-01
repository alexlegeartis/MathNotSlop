import Plan

open Finset Nat Filter
open scoped BigOperators Topology
namespace ErdosShift

theorem choose_tail (D : ℝ) (N : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ T≥N, D*primeTail T≤ε := by
  have ht : Tendsto (fun n=>D*primeTail n) atTop (𝓝 0) := by
    simpa using primeTail_vanish.const_mul D
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp ht ε hε
  refine ⟨max N K,le_max_left _ _,?_⟩
  have hh := hK (max N K) (le_max_right _ _)
  rw [Real.dist_eq,sub_zero] at hh
  exact (abs_lt.mp hh).2.le

theorem finite_tail_charge (F : Finset ℕ) (γ : ℕ→ℝ) (R M : ℕ)
    (ρ B C : ℝ) (hρ : 0≤ρ) (hB : 0≤B) (hC : 0≤C)
    (hF : ∀ k∈F,R<k)
    (hγ : ∀ k∈F, γ k ≤ ρ*B*(if M<k then C else 1)/(k:ℝ)^2) :
    ∑ k∈F,γ k ≤ ρ*B*primeTail R+ρ*B*C*primeTail M := by
  have h₁ : ∑ k∈F,γ k ≤ ∑ k∈F,(ρ*B*(k:ℝ)⁻¹^2+
      if M<k then ρ*B*C*(k:ℝ)⁻¹^2 else 0) := by
    apply Finset.sum_le_sum
    intro k hk
    apply (hγ k hk).trans
    by_cases h : M<k
    · simp [h,div_eq_mul_inv,inv_pow]
      positivity
    · simp [h,div_eq_mul_inv,inv_pow]
  apply h₁.trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,← Finset.mul_sum]
  exact _root_.add_le_add
    (mul_le_mul_of_nonneg_left (primeTail_sums _ R hF) (by positivity))
    (mul_le_mul_of_nonneg_left (primeTail_sums _ M (fun k hk=>(Finset.mem_filter.mp hk).2)) (by positivity))

theorem positive_from_event (S : Finset ℕ) (L r : ℕ→ℕ) (hp : ∀ p∈S,p.Prime)
    (P R i : ℕ)
    (hgood : ∀ m, R<m → event S L r m → ¬initialBad S L r P R m → trunc m R=i)
    (hinit : ((R+1:ℕ):ℝ)*primeTail P ≤ 1/8)
    (hlate : ∀ T : ℕ, ∑ k∈Finset.Ioc R T,gamma S L r hp k ≤ eventMass S L/4) :
    0<beta i := by
  classical
  let ρ := eventMass S L
  have hρ : 0<ρ := eventMass_pos S L hp
  obtain ⟨T0,hT0⟩ := exists_nat_gt (boundC 1/(ρ/8))
  let T := max T0 R
  have hlateT : boundC 1/(T+1:ℝ) ≤ ρ/8 := by
    have hh := (div_lt_iff₀ (by positivity : 0<ρ/8)).mp hT0
    apply (div_le_iff₀ (by positivity : 0<(T+1:ℝ))).mpr
    have hT : (T0:ℝ) ≤ T := by exact_mod_cast le_max_left T0 R
    nlinarith
  let F (X : ℕ) := ∑ k∈Finset.Ioc R T, freq X (fun m=>event S L r m ∧ isMatch m k)
  have hF : Tendsto F atTop (𝓝 (∑ k∈Finset.Ioc R T,gamma S L r hp k)) :=
    tendsto_finset_sum _ (fun k _=>gamma_density S L r hp k)
  have hfreq (X : ℕ) : freq X (event S L r) ≤ freq X (fun m=>ErdosShift.R m=i) + (R:ℝ)/(X:ℝ) +
      freq X (initialBad S L r P R) + F X + ρ/8 := by
    have hh : freq X (event S L r) ≤ freq X (fun m=>
      ErdosShift.R m=i ∨ m≤R ∨ initialBad S L r P R m ∨
      (∃ k∈Finset.Ioc R T,event S L r m ∧ isMatch m k) ∨ late m T) := by
      apply freq_mono
      intro m hm hmX he
      by_cases hR : ErdosShift.R m=i
      · exact Or.inl hR
      · right
        by_cases hsmall : m≤R
        · exact Or.inl hsmall
        · right
          by_cases hbad : initialBad S L r P R m
          · exact Or.inl hbad
          · right
            have htr := hgood m (by omega) he hbad
            have hl : late m R := by
              by_contra! h
              exact hR ((no_late_eq h).trans htr)
            obtain ⟨k,hk,hmatch⟩ := hl
            by_cases hkT : k≤T
            · exact Or.inl ⟨k,Finset.mem_Ioc.mpr ⟨hk,hkT⟩,he,hmatch⟩
            · exact Or.inr ⟨k,by omega,hmatch⟩
    have hz : freq X (fun m=>late m T) ≤ ρ/8 := by simpa using (late_freq_bound 1 T X).trans (by simpa using hlateT)
    have h0 := freq_union X (fun m=>ErdosShift.R m=i)
      (fun m=> m≤R ∨ initialBad S L r P R m ∨ (∃ k∈Finset.Ioc R T,event S L r m ∧ isMatch m k) ∨ late m T)
    have h1 := freq_union X (fun m=>m≤R)
      (fun m=>initialBad S L r P R m ∨ (∃ k∈Finset.Ioc R T,event S L r m ∧ isMatch m k) ∨ late m T)
    have h2 := freq_union X (initialBad S L r P R)
      (fun m=>(∃ k∈Finset.Ioc R T,event S L r m ∧ isMatch m k) ∨ late m T)
    have h3 := freq_union X (fun m=>∃ k∈Finset.Ioc R T,event S L r m ∧ isMatch m k) (fun m=>late m T)
    have h4 : freq X (fun m=>∃ k∈Finset.Ioc R T,event S L r m ∧ isMatch m k) ≤ F X :=
      freq_union_fin _ _ _
    linarith [hh,hz,h0,h1,h2,h3,h4,freq_small X R]
  have hbad := initialBad_event_upper S L r hp P R (show 0<ρ/8 by positivity)
  have hfreq' : ∀ᶠ X in atTop, freq X (event S L r) ≤
      freq X (fun m=>ErdosShift.R m=i)+(R:ℝ)/(X:ℝ)+ρ/4+F X+ρ/8 := by
    filter_upwards [hbad] with X hX
    have hI : eventMass S L*((R+1:ℕ):ℝ)*primeTail P ≤ ρ/8 := by
      rw [mul_assoc]
      have h := mul_le_mul_of_nonneg_left hinit hρ.le
      simpa only [ρ,div_eq_mul_inv,mul_assoc,one_mul] using h
    linarith [hfreq X,hX,hI]
  have ht : Tendsto (fun X=>freq X (fun m=>ErdosShift.R m=i)+(R:ℝ)/(X:ℝ)+ρ/4+F X+ρ/8) atTop
      (𝓝 (beta i+0+ρ/4+(∑ k∈Finset.Ioc R T,gamma S L r hp k)+ρ/8)) :=
    ((((beta_density i).add (tendsto_const_div_atTop_nhds_zero_nat _)).add_const _).add hF).add_const _
  have hbound := le_of_tendsto_of_tendsto (event_density S L r hp) ht hfreq'
  change ρ ≤ _ at hbound
  have hlast := hlate T
  change _ ≤ ρ/4 at hlast
  linarith

theorem positive_for_desired (H : Finset ℕ) (hH : ∀ h∈H,0<h ∧ (h=1∨h.Prime)) :
    0<beta (desired H).card := by
  classical
  let B := boundC 6*planConst H
  have hB : 0<B := mul_pos (boundC_pos _) (planConst_pos _)
  obtain ⟨R,hR0,hRtail⟩ := choose_tail B (max 1 (H.sup id)) (by norm_num : (0:ℝ)<1/8)
  have hR : 0<R := by have := le_max_left 1 (H.sup id); omega
  have hHR (h : ℕ) (hh : h∈H) : h≤R := (Finset.le_sup (f:=id) hh).trans ((le_max_right 1 _).trans hR0)
  obtain ⟨P,hP,hPtail⟩ := choose_tail (R+1:ℝ) R (by norm_num : (0:ℝ)<1/8)
  obtain ⟨Q,hQcard,hQ⟩ := primes_above H.card P
  let e : H≃Q := Finset.equivOfCardEq hQcard.symm
  let D := J 6^(primeSet P).card
  have hD1 : 1≤D := one_le_pow₀ (J_ge_one _)
  have hD : 0≤D := by linarith
  obtain ⟨M,hM,hMtail⟩ := choose_tail (B*D) R (by norm_num : (0:ℝ)<1/8)
  let A := M+1
  have hA : 0<A := by dsimp [A]; omega
  have hMA : M<2^A := lt_of_lt_of_le M.lt_two_pow_self (Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [A]; omega))
  have hRA : R<2^A := hM.trans_lt hMA
  let S := primeSet P∪Q
  let L := Lplan P A e
  let r := rplan P e
  have hp (p : ℕ) (hp : p∈S) : p.Prime := by
    rcases Finset.mem_union.mp hp with hp|hp
    · exact (mem_primeSet.mp hp).2
    · exact (hQ p hp).1
  let ρ := eventMass S L
  have hρ : 0<ρ := eventMass_pos S L hp
  have hpriv : privateConst 6 Q L = planConst H := privateConst_plan e (fun q hq=>(hQ q hq).2)
  have hL (p : ℕ) (hp' : p∈primeSet P) : L p=A := Lplan_small e (mem_primeSet.mp hp').1
  have hr (p : ℕ) (hp' : p∈primeSet P) : r p=0 := rplan_small e (mem_primeSet.mp hp').1
  have hQ' (q : ℕ) (hq : q∈Q) : q.Prime ∧ P<q ∧ 0<L q := by
    refine ⟨(hQ q hq).1,(hQ q hq).2,?_⟩
    change 0<Lplan P A e q
    rw [show q=(⟨q,hq⟩:Q).val by rfl,Lplan_private e ⟨q,hq⟩ (hQ q hq).2]
    omega
  have hγ (k : ℕ) (hk : 0<k) : gamma S L r hp k ≤ ρ*B*(if M<k then D else 1)/(k:ℝ)^2 := by
    have hbase := gamma_split_bound P A Q L r hA hQ' hL hr hp k hk
    rw [hpriv] at hbase
    apply hbase.trans
    change ρ*B*(if k<2^A then 1 else D)/(k:ℝ)^2 ≤ _
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : M<k
    · rw [if_pos h]
      split
      · exact hD1
      · exact le_rfl
    · rw [if_neg h,if_pos (by omega)]
  apply positive_from_event S L r hp P R (desired H).card
  · intro m hm he hbad
    unfold trunc
    rw [plan_offsets e hQ (fun h hh=>⟨(hH h hh).1,hHR h hh,(hH h hh).2⟩) hR hP hRA hm he hbad]
  · push_cast
    exact hPtail
  · intro T
    have hsum := finite_tail_charge (Finset.Ioc R T) (gamma S L r hp) R M ρ B D hρ.le hB.le hD
      (fun k hk=>(Finset.mem_Ioc.mp hk).1) (fun k hk=>hγ k (by have := (Finset.mem_Ioc.mp hk).1; omega))
    have hsum' : ρ*B*primeTail R + ρ*B*D*primeTail M ≤ ρ/4 := by
      calc
        _ = ρ*(B*primeTail R + B*D*primeTail M) := by ring
        _ ≤ ρ*(1/8+1/8) := mul_le_mul_of_nonneg_left (by linarith) hρ.le
        _ = _ := by ring
    exact hsum.trans hsum'

theorem beta_positive (i : ℕ) : 0<beta i := by
  by_cases hi : i=0
  · subst i
    have h := positive_for_desired ({1}:Finset ℕ) (by intro h hh; have := Finset.mem_singleton.mp hh; subst h; simp)
    simpa [desired] using h
  · obtain ⟨H,hcard,hH⟩ := primes_above (i-1) 1
    have hnot : 1∉H := fun h=>(lt_irrefl 1) (hH 1 h).2
    have hh := positive_for_desired H (fun h hh=>⟨by have := (hH h hh).2; omega,Or.inr (hH h hh).1⟩)
    have he : (desired H).card=i := by
      rw [desired,if_neg hnot,Finset.card_insert_of_notMem hnot,hcard]
      omega
    simpa only [he] using hh

theorem erdos_1979 : ∃ β : ℕ→ℝ, (∀ i, HasDensity (fun m=>ErdosShift.R m=i) (β i) ∧ 0<β i) ∧ HasSum β 1 :=
  ⟨beta,fun i=>⟨beta_density i,beta_positive i⟩,beta_hasSum⟩

#print axioms beta_positive
#print axioms erdos_1979
end ErdosShift
