import MobiusTwo
import Mathlib.Data.Nat.Choose.Sum
open scoped BigOperators
open Finset Matrix
namespace CrossOddtown

def thresholdProfile (k t : ℕ) (P : Part k) : ZMod 2 :=
  if P.parts.card < t then 1 else 0

def splitSet {k : ℕ} (P : Part k) (q : ∀ B : PB P, Finpartition B.1) : Finset (PB P) :=
  univ.filter (fun B => (q B).parts.card=2)

def largeSet {k : ℕ} (P : Part k) : Finset (PB P) :=
  univ.filter (fun B => 2≤B.1.card)

theorem largeSet_card {k : ℕ} (P : Part k) : (largeSet P).card=bcount P := by
  classical
  have he : (largeSet P).image Subtype.val = nonBlocks P := by
    ext B
    simp only [largeSet,nonBlocks,mem_image,mem_filter,mem_univ,true_and,Subtype.exists]
    constructor
    · rintro ⟨C,hC,hlarge,rfl⟩
      exact ⟨hC,hlarge⟩
    · rintro ⟨hB,hB'⟩
      exact ⟨B,hB,hB',rfl⟩
  rw [bcount,← he,card_image_of_injective _ Subtype.val_injective]

theorem split_card_sum {k : ℕ} (P : Part k) (q : ∀ B : PB P, Finpartition B.1)
    (H : ∀ B, (q B).parts.card ≤ 2) :
    (∑ B : PB P, (q B).parts.card) = P.parts.card + (splitSet P q).card := by
  classical
  have he (B : PB P) : (q B).parts.card = 1 + if B∈splitSet P q then 1 else 0 := by
    have hh := local_count_pos B (q B)
    by_cases h : (q B).parts.card=2
    · simp [splitSet,h]
    · have h1 : (q B).parts.card=1 := by have := H B; omega
      simp [splitSet,h1]
  simp only [he,Finset.sum_add_distrib,Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.sum_boole]
  have hS : ((univ : Finset (PB P)).filter (·∈splitSet P q)) = splitSet P q := by ext B; simp
  rw [hS]
  exact congrArg (· + (splitSet P q).card) (pb_card P)

def localFlag {k : ℕ} {P : Part k} (T : Finset (PB P)) (B : PB P)
    (q : Finpartition B.1) : ZMod 2 :=
  if (q.parts.card = if B∈T then 2 else 1) then 1 else 0

theorem flag_product {k : ℕ} (P : Part k) (T : Finset (PB P))
    (q : ∀ B : PB P, Finpartition B.1) :
    (∏ B : PB P, localFlag T B (q B)) =
      if (∀ B, (q B).parts.card ≤ 2) ∧ splitSet P q = T then 1 else 0 := by
  classical
  have hh : (∀ B, (q B).parts.card = (if B∈T then 2 else 1)) ↔
      (∀ B, (q B).parts.card ≤ 2) ∧ splitSet P q=T := by
    constructor
    · intro H
      refine ⟨fun B => ?_,?_⟩
      · rw [H B]; split_ifs <;> decide
      · ext B
        simp only [splitSet, mem_filter,mem_univ,true_and,H B]
        split_ifs <;> simp_all
    · rintro ⟨H,hS⟩ B
      have hh := local_count_pos B (q B)
      have he : B∈T ↔ (q B).parts.card=2 := by rw [← hS]; simp [splitSet]
      by_cases h : B∈T
      · simp [h,he.mp h]
      · have h' : (q B).parts.card=1 := by
          have := H B
          have hn : (q B).parts.card≠2 := fun hk => h (he.mpr hk)
          omega
        simp [h,h']
  by_cases H : (∀ B, (q B).parts.card ≤ 2) ∧ splitSet P q=T
  · rw [if_pos H]
    apply Finset.prod_eq_one
    intro B _
    simp [localFlag,hh.mpr H B]
  · rw [if_neg H]
    have hn : ¬∀ B, (q B).parts.card=(if B∈T then 2 else 1) := fun hc => H (hh.mp hc)
    push Not at hn
    obtain ⟨B,hB⟩ := hn
    exact Finset.prod_eq_zero (mem_univ B) (by simp [localFlag,hB])

theorem sum_localFlag {k : ℕ} {P : Part k} (T : Finset (PB P)) (B : PB P) :
    (∑ q : Finpartition B.1, localFlag T B q) =
      if B∈T then (if 2≤B.1.card then 1 else 0) else 1 := by
  classical
  have hnon := P.nonempty_of_mem_parts B.2
  by_cases hB : B∈T
  · simp only [localFlag, if_pos hB]
    rw [Finset.sum_boole, ← Fintype.card_subtype, two_partition_card hnon]
    by_cases h : 2≤B.1.card
    · rw [if_pos h, Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide))]
      have hn : B.1.card-1 ≠ 0 := by omega
      have h2 : (2:ZMod 2)=0 := by decide
      rw [Nat.cast_pow]
      change (2:ZMod 2)^(B.1.card-1) - 1 = 1
      rw [h2,zero_pow hn]
      decide
    · have h' : B.1.card=1 := by have := card_pos.mpr hnon; omega
      simp [h']
  · simp only [localFlag, if_neg hB]
    rw [Finset.sum_boole, ← Fintype.card_subtype, one_partition_card hnon]
    rfl

theorem product_localFlag {k : ℕ} (P : Part k) (T : Finset (PB P)) :
    (∏ B : PB P, ∑ q : Finpartition B.1, localFlag T B q) =
      if T⊆largeSet P then 1 else 0 := by
  classical
  simp only [sum_localFlag]
  by_cases H : T⊆largeSet P
  · rw [if_pos H]
    apply Finset.prod_eq_one
    intro B _
    by_cases hB : B∈T
    · have hlarge : 2≤B.1.card := (mem_filter.mp (H hB)).2
      simp [hB,hlarge]
    · simp [hB]
  · rw [if_neg H]
    obtain ⟨B,hB,hN⟩ : ∃ B∈T, B∉largeSet P := by
      by_contra hn
      push Not at hn
      exact H hn
    have hsmall : ¬2≤B.1.card := by simpa [largeSet] using hN
    exact Finset.prod_eq_zero (mem_univ B) (by simp [hB,hsmall])

theorem threshold_refinement_sum {k t : ℕ} (P : Part k) :
    coeff (thresholdProfile k t) P =
      ∑ q : (∀ B : PB P, Finpartition B.1),
        if (∀ B, (q B).parts.card≤2) ∧ (∑ B, (q B).parts.card)<t then 1 else 0 := by
  classical
  rw [mobius_mod2]
  have he (Q : Part k) : thresholdProfile k t Q * mu2 Q P =
      if Q≤P then (if (∀ B : PB P,(localPart P Q B).parts.card≤2) ∧ Q.parts.card<t then 1 else 0) else 0 := by
    unfold thresholdProfile mu2 TwoRefines
    split_ifs <;> simp_all
  simp only [he]
  rw [← Finset.sum_filter]
  change (∑ Q ∈ lowerSet P,
    if (∀ B : PB P, (localPart P Q B).parts.card≤2) ∧ Q.parts.card<t then 1 else 0) = _
  rw [← Finset.sum_attach]
  change (∑ Q : {Q // Q∈lowerSet P},
    if (∀ B : PB P, (localPart P Q.1 B).parts.card≤2) ∧ Q.1.parts.card<t then 1 else 0) = _
  apply Fintype.sum_equiv (refinementEquiv P)
  intro Q
  have hc : Q.1.parts.card = ∑ B : PB P, (localPart P Q.1 B).parts.card := by
    rw [← card_join,join_local ((mem_lowerSet _ _).mp Q.2)]
  simp [refinementEquiv,hc]

theorem flag_expansion {k t : ℕ} (P : Part k) (q : ∀ B : PB P, Finpartition B.1) :
    (if (∀ B, (q B).parts.card≤2) ∧ (∑ B, (q B).parts.card)<t then (1:ZMod 2) else 0) =
      ∑ T : Finset (PB P), (if P.parts.card+T.card<t then 1 else 0) *
        ∏ B : PB P, localFlag T B (q B) := by
  classical
  simp only [flag_product]
  by_cases H : ∀ B, (q B).parts.card≤2
  · have he (T : Finset (PB P)) :
        (if P.parts.card+T.card<t then (1:ZMod 2) else 0) *
          (if (∀ B, (q B).parts.card≤2) ∧ splitSet P q=T then 1 else 0) =
        if T=splitSet P q then (if P.parts.card+(splitSet P q).card<t then 1 else 0) else 0 := by
      by_cases h : T=splitSet P q
      · subst T
        simp only [H,if_true]
        have hTrue : (∀ _B : PB P, True) ∧ True := ⟨fun _ => trivial,trivial⟩
        simp only [if_pos hTrue,mul_one]
      · have hcond : ¬((∀ B, (q B).parts.card≤2) ∧ splitSet P q=T) := fun hh => h hh.2.symm
        simp only [if_neg hcond, if_neg h, mul_zero]
    rw [Finset.sum_congr rfl (fun T _ => he T), Finset.sum_ite_eq']
    simp only [mem_univ, if_true, H, split_card_sum P q H]
    simp
  · rw [if_neg (fun hh => H hh.1)]
    symm
    apply Finset.sum_eq_zero
    intro T _
    have hcond : ¬((∀ B, (q B).parts.card≤2) ∧ splitSet P q=T) := fun hh => H hh.1
    simp only [if_neg hcond,mul_zero]

theorem threshold_coefficient_sum {k t : ℕ} (P : Part k) :
    coeff (thresholdProfile k t) P =
      ∑ j ∈ range (bcount P+1), (if P.parts.card+j<t then ((bcount P).choose j : ZMod 2) else 0) := by
  classical
  rw [threshold_refinement_sum]
  simp only [flag_expansion]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← Fintype.prod_sum (κ := fun B : PB P => Finpartition B.1),
    product_localFlag]
  have hterm (T : Finset (PB P)) :
      (if P.parts.card+T.card<t then (1:ZMod 2) else 0) * (if T⊆largeSet P then 1 else 0) =
        if T∈(largeSet P).powerset then (if P.parts.card+T.card<t then 1 else 0) else 0 := by
    simp only [mem_powerset]
    split_ifs <;> simp_all
  simp only [hterm]
  rw [← Finset.sum_filter]
  have hfilter : ((univ : Finset (Finset (PB P))).filter (·∈(largeSet P).powerset)) =
      (largeSet P).powerset := by ext T; simp
  rw [hfilter, Finset.sum_powerset_apply_card (fun j => if P.parts.card+j<t then (1:ZMod 2) else 0),
      largeSet_card]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp_all

end CrossOddtown

