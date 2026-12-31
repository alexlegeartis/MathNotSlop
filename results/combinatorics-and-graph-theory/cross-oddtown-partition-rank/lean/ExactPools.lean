import PrimeResults
open scoped BigOperators
open Finset Matrix
namespace CrossOddtown

variable {F : Type*} [Field F]

abbrev ValidLabel {k : ℕ} (P : Part k) (L : ℕ) :=
  {z : PB P × Fin (L+1) // 2≤z.1.1.card ∨ z.2=0}
abbrev SmallBlock {k : ℕ} (P : Part k) := {B : PB P // ¬2≤B.1.card}
abbrev LargeBlock {k : ℕ} (P : Part k) := {B : PB P // 2≤B.1.card}

def largeBlockEquiv {k : ℕ} (P : Part k) : LargeBlock P ≃ NB P where
  toFun B := ⟨B.1.1,mem_filter.mpr ⟨B.1.2,B.2⟩⟩
  invFun B := ⟨⟨B.1,nb_mem B⟩,nb_large B⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem smallBlock_card {k : ℕ} (P : Part k) :
    Fintype.card (SmallBlock P) = P.parts.card-bcount P := by
  rw [Fintype.card_subtype_compl, pb_card,Fintype.card_congr (largeBlockEquiv P),nb_card]

noncomputable def validLabelEquiv {k : ℕ} (P : Part k) (L : ℕ) :
    ValidLabel P L ≃ (NB P × Fin (L+1)) ⊕ SmallBlock P := by
  classical
  let toFun' (z : ValidLabel P L) : (NB P × Fin (L+1)) ⊕ SmallBlock P :=
    if h : 2≤z.1.1.1.card then Sum.inl (largeBlockEquiv P ⟨z.1.1,h⟩,z.1.2)
    else Sum.inr ⟨z.1.1,h⟩
  let inv (z : (NB P × Fin (L+1)) ⊕ SmallBlock P) : ValidLabel P L :=
    match z with
    | Sum.inl (B,z) => ⟨(⟨B.1,nb_mem B⟩,z),Or.inl (nb_large B)⟩
    | Sum.inr B => ⟨(B.1,0),Or.inr rfl⟩
  refine ⟨toFun',inv,?_,?_⟩
  · intro z
    unfold toFun'
    split_ifs with h
    · rfl
    · have h0 := z.2.resolve_left h
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact h0.symm
  · intro z
    rcases z with ⟨B,z⟩|B
    · simp [toFun',inv,nb_large B,largeBlockEquiv]
    · simp [toFun',inv,B.2]

theorem validLabel_card {k : ℕ} (P : Part k) (L : ℕ) :
    Fintype.card (ValidLabel P L) = bcount P*(L+1)+(P.parts.card-bcount P) := by
  rw [Fintype.card_congr (validLabelEquiv P L)]
  rw [Fintype.card_sum,Fintype.card_prod,nb_card,Fintype.card_fin,smallBlock_card]

noncomputable def blockLabelExact {k L : ℕ} (P : Part k) (x y : NB P → Fin (L+1))
    (a : Fin k) : ValidLabel P L :=
  ⟨blockLabel P x y a, by
    by_cases h : 2≤(P.part a).card
    · exact Or.inl h
    · exact Or.inr (by simp [blockLabel,h])⟩

noncomputable def poolTupleExact {k L m : ℕ} (P : Part k) (J : ValidLabel P L ↪ Fin m)
    (x y : NB P → Fin (L+1)) : Fin k → Fin m :=
  fun a => J (blockLabelExact P x y a)

theorem pool_le_iff_exact {k L m : ℕ} (P Q : Part k) (J : ValidLabel P L ↪ Fin m)
    (x y : NB P → Fin (L+1)) :
    Q ≤ equalityPart (poolTupleExact P J x y) ↔
      Q ≤ P ∧ ∀ h ∈ refIndex P Q, x h = y h := by
  classical
  rw [refines_equality_iff]
  constructor
  · intro H
    have hQP : Q ≤ P := by
      apply (part_refines_iff Q P).mpr
      intro a b hb
      have he := congrArg Subtype.val (J.injective (H a b hb))
      have hep : P.part a = P.part b := congrArg (fun z : PB P × Fin (L+1) => z.1.1) he
      exact (P.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a)).mpr hep.symm
    refine ⟨hQP,?_⟩
    intro h hh
    have hlarge := (mem_refIndex P Q h).mp hh
    obtain ⟨b,hb,hne⟩ : ∃ b ∈ Q.part (rep h), b ≠ rep h := by
      by_contra H'
      push Not at H'
      have hs : Q.part (rep h) ⊆ {rep h} := by
        intro z hz
        exact mem_singleton.mpr (H' z hz)
      have hc := card_le_card hs
      simp only [card_singleton] at hc
      omega
    have hp : P.part b = h.1 := by
      rw [part_eq_of_related (refines_subset hQP _ hb), part_rep h]
    have he := congrArg (fun z : ValidLabel P L => z.1.2) (J.injective (H (rep h) b hb))
    change (blockLabel P x y (rep h)).2 = (blockLabel P x y b).2 at he
    rw [blockLabel_snd_large x y h _ (part_rep h), blockLabel_snd_large x y h _ hp] at he
    simpa [hne] using he
  · rintro ⟨hQP,H⟩ a b hb
    have hP := refines_subset hQP _ hb
    have he : P.part b = P.part a := part_eq_of_related hP
    apply congrArg J
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext he.symm
    · change (blockLabel P x y a).2 = (blockLabel P x y b).2
      by_cases h : 2 ≤ (P.part a).card
      · let B : NB P := ⟨P.part a, mem_filter.mpr ⟨P.part_mem.mpr (mem_univ _),h⟩⟩
        rw [blockLabel_snd_large x y B a rfl, blockLabel_snd_large x y B b he]
        by_cases ha : a = rep B <;> by_cases hb' : b = rep B
        · simp [ha,hb']
        · have hs : ({a,b} : Finset (Fin k)) ⊆ Q.part a := by
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with hza | hzb
            · rw [hza]; exact Q.mem_part (mem_univ _)
            · rwa [hzb]
          have hc := card_le_card hs
          rw [card_pair (by intro hab; exact hb' (hab ▸ ha))] at hc
          have hr : B ∈ refIndex P Q := (mem_refIndex _ _ _).mpr (ha ▸ hc)
          simp [ha,hb',H B hr]
        · have hs : ({a,b} : Finset (Fin k)) ⊆ Q.part a := by
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with hza | hzb
            · rw [hza]; exact Q.mem_part (mem_univ _)
            · rwa [hzb]
          have hc := card_le_card hs
          rw [card_pair (by intro hab; exact ha (hab.symm ▸ hb'))] at hc
          have hr : B ∈ refIndex P Q := (mem_refIndex _ _ _).mpr (hb' ▸ (part_eq_of_related hb).symm ▸ hc)
          simp [ha,hb',H B hr]
        · simp [ha,hb']
      · have hb'' : ¬2 ≤ (P.part b).card := by rwa [he]
        simp [blockLabel,h,hb'']

theorem row_pool_same_exact {k L m : ℕ} (P : Part k) (J : ValidLabel P L ↪ Fin m)
    (x y y' : NB P → Fin (L+1)) (a : Fin k) (ha : RowRole P a) :
    poolTupleExact P J x y a = poolTupleExact P J x y' a := by
  classical
  obtain ⟨h,hP,hr⟩ := (rowRole_iff P a).mp ha
  apply congrArg J
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change (blockLabel P x y a).2 = (blockLabel P x y' a).2
    rw [blockLabel_snd_large x y h a hP, blockLabel_snd_large x y' h a hP]
    simp [hr]

theorem col_pool_same_exact {k L m : ℕ} (P : Part k) (J : ValidLabel P L ↪ Fin m)
    (x x' y : NB P → Fin (L+1)) (a : Fin k) (ha : ¬RowRole P a) :
    poolTupleExact P J x y a = poolTupleExact P J x' y a := by
  classical
  apply congrArg J
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change (blockLabel P x y a).2 = (blockLabel P x' y a).2
    by_cases h : 2 ≤ (P.part a).card
    · let B : NB P := ⟨P.part a,mem_filter.mpr ⟨P.part_mem.mpr (mem_univ a),h⟩⟩
      rw [blockLabel_snd_large x y B a rfl, blockLabel_snd_large x' y B a rfl]
      have hne : a ≠ rep B := fun he => ha ⟨B,he⟩
      simp [hne]
    · simp [blockLabel,h]

noncomputable def exactProfileMatrix {k L m : ℕ} (P : Part k) (J : ValidLabel P L ↪ Fin m)
    (f : Part k → F) : Matrix (NB P → Fin (L+1)) (NB P → Fin (L+1)) F :=
  fun x y => f (equalityPart (poolTupleExact P J x y))

theorem exactProfileMatrix_upper {k L m n p : ℕ} [Fact p.Prime] (P : Part k)
    (J : ValidLabel P L ↪ Fin m) (f : Part k → ZMod p)
    (A : Fin k → Fin m → Finset (Fin n))
    (H : ∀ i, (intersectionSize A i : ZMod p) = f (equalityPart i)) :
    (exactProfileMatrix P J f).rank ≤ n := by
  classical
  let U : Matrix (NB P → Fin (L+1)) (Fin n) (ZMod p) :=
    fun x z => if ∀ a, RowRole P a → z ∈ A a (poolTupleExact P J x (fun _ => 0) a) then 1 else 0
  let V : Matrix (Fin n) (NB P → Fin (L+1)) (ZMod p) :=
    fun z y => if ∀ a, ¬RowRole P a → z ∈ A a (poolTupleExact P J (fun _ => 0) y a) then 1 else 0
  have he : exactProfileMatrix P J f = U*V := by
    ext x y
    change f (equalityPart (poolTupleExact P J x y)) = ∑ z, U x z * V z y
    rw [← H, natCast_intersection]
    apply Finset.sum_congr rfl
    intro z hz
    have hh : (∀ a, z ∈ A a (poolTupleExact P J x y a)) ↔
      (∀ a, RowRole P a → z ∈ A a (poolTupleExact P J x (fun _ => 0) a)) ∧
      (∀ a, ¬RowRole P a → z ∈ A a (poolTupleExact P J (fun _ => 0) y a)) := by
      constructor
      · intro H'
        exact ⟨fun a ha => row_pool_same_exact P J x y _ a ha ▸ H' a,
          fun a ha => col_pool_same_exact P J x _ y a ha ▸ H' a⟩
      · rintro ⟨HL,HR⟩ a
        by_cases ha : RowRole P a
        · rw [row_pool_same_exact P J x y _ a ha]; exact HL a ha
        · rw [col_pool_same_exact P J x _ y a ha]; exact HR a ha
    simp only [hh,U,V]
    split_ifs <;> simp_all
  rw [he]
  exact (Matrix.rank_mul_le_left U V).trans (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_width U)

theorem exactProfileMatrix_expansion {k L m : ℕ} (P : Part k) (J : ValidLabel P L ↪ Fin m)
    (f c : Part k → F) (H : ZetaExpansion f c) (x y : NB P → Fin (L+1)) :
    exactProfileMatrix P J f x y =
      ∑ Q : Part k, coeffTerm P Q c x y := by
  classical
  change f (equalityPart (poolTupleExact P J x y)) = _
  rw [H, lowerSet, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro Q hQ
  simp only [coeffTerm, pool_le_iff_exact, partialMono_ite]
  split_ifs <;> simp_all

theorem exactProfileMatrix_lower {k L m : ℕ} (P : Part k) (J : ValidLabel P L ↪ Fin m)
    (f c : Part k → F) (H : ZetaExpansion f c) (hP : c P ≠ 0)
    (hmax : ∀ Q, c Q ≠ 0 → bcount Q ≤ bcount P)
    (hmin : ∀ Q, c Q ≠ 0 → bcount Q = bcount P → nRoles P ≤ nRoles Q) :
    L^(bcount P) ≤ (exactProfileMatrix P J f).rank := by
  classical
  let B := (exactProfileMatrix P J f).submatrix (fun x : NB P → Fin L => fun h => (x h).succ) id
  let D : Matrix (NB P → Fin (L+1)) (NB P → Fin L) F := fun z y => ∏ h, diff (y h) (z h)
  have he : B*D = c P • (1 : Matrix (NB P → Fin L) (NB P → Fin L) F) := by
    ext x y
    change (∑ z : NB P → Fin (L+1), exactProfileMatrix P J f (fun h => (x h).succ) z *
      ∏ h, diff (y h) (z h)) = c P * (1 : Matrix (NB P → Fin L) (NB P → Fin L) F) x y
    simp only [exactProfileMatrix_expansion P J f c H, coeffTerm, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm (Q : Part k) :
        (∑ z : NB P → Fin (L+1), (if Q≤P then c Q * partialMono (refIndex P Q) (fun h => (x h).succ) z else 0) *
          ∏ h, diff (y h) (z h)) =
          if Q=P then c P * (∏ h, delta (x h) (y h)) else 0 := by
      by_cases hQP : Q≤P
      · simp only [if_pos hQP, mul_assoc, ← Finset.mul_sum, mixedPartial]
        by_cases hQ : Q=P
        · subst Q
          have hr : refIndex P P = univ := by
            ext h
            simp [mem_refIndex, part_rep, nb_large h]
          simp [hr]
        · rw [if_neg hQ]
          by_cases hcf : c Q = 0
          · simp [hcf]
          · have hn : refIndex P Q ≠ univ := fun hf => hQ (refIndex_top_unique P Q hQP hf
              (hmax Q hcf) (hmin Q hcf))
            rw [if_neg hn, mul_zero]
      · have hne : Q ≠ P := fun e => hQP (e ▸ le_rfl)
        simp [hQP,hne]
    simp only [hterm]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, prod_delta_eq_general]
  have hs : c P ∈ nonZeroDivisors F := mem_nonZeroDivisors_of_ne_zero hP
  calc
    L^(bcount P) = (B*D).rank := by
      rw [he, Matrix.rank_smul_of_mem_nonZeroDivisors _ hs, Matrix.rank_one, Fintype.card_fun, Fintype.card_fin, nb_card]
    _ ≤ B.rank := Matrix.rank_mul_le_left _ _
    _ ≤ (exactProfileMatrix P J f).rank := Matrix.rank_submatrix_le _ _ _

theorem profile_exact_pools {k L m n p : ℕ} [Fact p.Prime]
    (P : Part k) (hm : bcount P*(L+1)+(P.parts.card-bcount P)≤m)
    (f : Part k → ZMod p) (hP : coeff f P ≠ 0)
    (hmax : ∀ Q, coeff f Q ≠ 0 → bcount Q ≤ bcount P)
    (hmin : ∀ Q, coeff f Q ≠ 0 → bcount Q = bcount P → nRoles P ≤ nRoles Q)
    (A : Fin k → Fin m → Finset (Fin n))
    (H : ∀ i, (intersectionSize A i : ZMod p) = f (equalityPart i)) :
    L^(bcount P) ≤ n := by
  let J := embedCard (ValidLabel P L) m (by rw [validLabel_card]; exact hm)
  exact (exactProfileMatrix_lower P J f (coeff f) (coeff_expansion f) hP hmax hmin).trans
    (exactProfileMatrix_upper P J f A H)

theorem profile_exact_floor_bound {k m n p : ℕ} [Fact p.Prime]
    (P : Part k) (hd : 0<bcount P)
    (f : Part k → ZMod p) (hP : coeff f P ≠ 0)
    (hmax : ∀ Q, coeff f Q ≠ 0 → bcount Q ≤ bcount P)
    (hmin : ∀ Q, coeff f Q ≠ 0 → bcount Q = bcount P → nRoles P ≤ nRoles Q)
    (A : Fin k → Fin m → Finset (Fin n))
    (H : ∀ i, (intersectionSize A i : ZMod p) = f (equalityPart i)) :
    ((m-(P.parts.card-bcount P))/bcount P-1)^(bcount P)≤n := by
  let d := bcount P
  let s := P.parts.card-bcount P
  by_cases h : 1≤(m-s)/d
  · have hm : d*(((m-s)/d-1)+1)+s≤m := by
      rw [Nat.sub_add_cancel h,Nat.mul_comm d]
      have h1 := Nat.div_mul_le_self (m-s) d
      have h2 : s≤m := by
        by_contra hn
        have h0 : m-s=0 := by omega
        rw [h0,Nat.zero_div] at h
        omega
      omega
    exact profile_exact_pools P hm f hP hmax hmin A H
  · have hz : (m-s)/d-1=0 := by omega
    change ((m-s)/d-1)^d≤n
    rw [hz,zero_pow (show d≠0 from Nat.ne_of_gt hd)]
    exact Nat.zero_le _

end CrossOddtown

