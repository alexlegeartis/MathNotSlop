import Coarsenings
open scoped BigOperators
open Finset Matrix
namespace CrossOddtown

noncomputable instance (k : ℕ) : DecidableLE (Part k) := Classical.decRel _

def TwoRefines {k : ℕ} (Q P : Part k) : Prop :=
  Q≤P ∧ ∀ B : PB P, (localPart P Q B).parts.card ≤ 2

theorem local_coarse_iff {k : ℕ} {P Q R : Part k} (hQ : Q≤P) (hR : R≤P) :
    Q≤R ↔ ∀ B : PB P, localPart P Q B ≤ localPart P R B := by
  constructor
  · intro hQR B C hC
    obtain ⟨hCQ,hCB⟩ := (mem_localPart_iff hQ B C).mp hC
    obtain ⟨D,hDR,hCD⟩ := hQR hCQ
    obtain ⟨E,hEP,hDE⟩ := hR hDR
    obtain ⟨a,ha⟩ := Q.nonempty_of_mem_parts hCQ
    have he := P.eq_of_mem_parts hEP B.2 (hDE (hCD ha)) (hCB ha)
    have hDB : D ⊆ B.1 := he ▸ hDE
    exact ⟨D,(mem_localPart_iff hR B D).mpr ⟨hDR,hDB⟩,hCD⟩
  · intro H C hC
    obtain ⟨B,hBP,hCB⟩ := hQ hC
    obtain ⟨D,hD,hCD⟩ := H ⟨B,hBP⟩ ((mem_localPart_iff hQ ⟨B,hBP⟩ C).mpr ⟨hC,hCB⟩)
    exact ⟨D,((mem_localPart_iff hR ⟨B,hBP⟩ D).mp hD).1,hCD⟩

noncomputable def intervalEquiv {k : ℕ} {P Q : Part k} (hQ : Q≤P) :
    {R : Part k // Q≤R ∧ TwoRefines R P} ≃ (∀ B : PB P, CoarseTwo (localPart P Q B)) := by
  classical
  let toFun' (R : {R : Part k // Q≤R ∧ TwoRefines R P}) (B : PB P) : CoarseTwo (localPart P Q B) :=
    ⟨localPart P R.1 B,(local_coarse_iff hQ R.2.2.1).mp R.2.1 B,R.2.2.2 B⟩
  let Rof (f : ∀ B : PB P, CoarseTwo (localPart P Q B)) := joinParts P (fun B => (f B).1)
  have hR (f : ∀ B : PB P, CoarseTwo (localPart P Q B)) : Rof f ≤ P := joinParts_le _ _
  let inv (f : ∀ B : PB P, CoarseTwo (localPart P Q B)) : {R : Part k // Q≤R ∧ TwoRefines R P} :=
    ⟨Rof f, (local_coarse_iff hQ (hR f)).mpr (by intro B; rw [local_join]; exact (f B).2.1),
      hR f, by intro B; rw [local_join]; exact (f B).2.2⟩
  refine ⟨toFun',inv,?_,?_⟩
  · intro R
    exact Subtype.ext (join_local R.2.2.1)
  · intro f
    funext B
    apply Subtype.ext
    exact local_join _ _ _

theorem local_self_one {k : ℕ} (P : Part k) (B : PB P) :
    (localPart P P B).parts.card = 1 := by
  have he : (localPart P P B).parts = {B.1} := by
    ext C
    rw [mem_localPart_iff le_rfl,mem_singleton]
    constructor
    · rintro ⟨hC,hCB⟩
      obtain ⟨a,ha⟩ := P.nonempty_of_mem_parts hC
      exact P.eq_of_mem_parts hC B.2 ha (hCB ha)
    · rintro rfl
      exact ⟨B.2,Subset.refl _⟩
  simp [he]

theorem local_one_all_eq {k : ℕ} {P Q : Part k} (hQ : Q≤P)
    (H : ∀ B : PB P, (localPart P Q B).parts.card = 1) : Q=P := by
  apply le_antisymm hQ
  intro B hBP
  have he := one_partition_unique (P.nonempty_of_mem_parts hBP) (localPart P Q ⟨B,hBP⟩)
      (H ⟨B,hBP⟩)
  have hh : B∈(localPart P Q ⟨B,hBP⟩).parts := by simp [he,Finpartition.indiscrete]
  exact ⟨B,((mem_localPart_iff hQ ⟨B,hBP⟩ B).mp hh).1,Subset.refl _⟩

noncomputable instance (P Q : Part k) : Fintype {R : Part k // Q≤R ∧ TwoRefines R P} := by
  classical
  exact Subtype.fintype _

theorem interval_count {k : ℕ} {P Q : Part k} (hQ : Q≤P) :
    (Fintype.card {R : Part k // Q≤R ∧ TwoRefines R P} : ZMod 2) = if Q=P then 1 else 0 := by
  classical
  rw [Fintype.card_congr (intervalEquiv hQ), Fintype.card_pi]
  have hc (B : PB P) : Fintype.card (CoarseTwo (localPart P Q B)) = 2^((localPart P Q B).parts.card-1) :=
    coarseTwo_card _ (P.nonempty_of_mem_parts B.2)
  simp only [hc, Nat.cast_prod, Nat.cast_pow]
  by_cases h : Q=P
  · subst Q
    simp [local_self_one]
  · rw [if_neg h]
    obtain ⟨B,hB⟩ : ∃ B : PB P, (localPart P Q B).parts.card ≠ 1 := by
      by_contra hn
      push Not at hn
      exact h (local_one_all_eq hQ hn)
    have hp := local_count_pos B (localPart P Q B)
    have hpos : (localPart P Q B).parts.card-1 ≠ 0 := by omega
    exact Finset.prod_eq_zero (mem_univ B) (by
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h2,zero_pow hpos])

noncomputable def mu2 {k : ℕ} (Q P : Part k) : ZMod 2 := by
  classical
  exact if TwoRefines Q P then 1 else 0

theorem interval_kernel {k : ℕ} (P Q : Part k) :
    (∑ R : Part k, if Q≤R then mu2 R P else 0) = if Q=P then (1:ZMod 2) else 0 := by
  classical
  by_cases hQ : Q≤P
  · have he : (∑ R : Part k, if Q≤R then mu2 R P else 0) =
      (Fintype.card {R : Part k // Q≤R ∧ TwoRefines R P} : ZMod 2) := by
      rw [Fintype.card_subtype, ← Finset.sum_boole]
      simp only [mu2]
      apply Finset.sum_congr rfl
      intro R _
      split_ifs <;> simp_all
    rw [he, interval_count hQ]
  · have hne : Q≠P := fun h => hQ (h ▸ le_rfl)
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    intro R _
    by_cases h : Q≤R
    · have h' : ¬TwoRefines R P := fun H => hQ (h.trans H.1)
      simp [h,mu2,h']
    · simp [h]

theorem mobius_mod2 {k : ℕ} (f : Part k → ZMod 2) (P : Part k) :
    coeff f P = ∑ R : Part k, f R * mu2 R P := by
  classical
  have hs : ∀ R, f R = ∑ Q : Part k, if Q≤R then coeff f Q else 0 := by
    intro R
    rw [← Finset.sum_filter]
    exact coeff_expansion f R
  simp only [hs, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm (Q : Part k) : (∑ R : Part k, (if Q≤R then coeff f Q else 0) * mu2 R P) =
      if Q=P then coeff f P else 0 := by
    calc
      _ = coeff f Q * ∑ R : Part k, if Q≤R then mu2 R P else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro R _
        by_cases H : Q≤R <;> simp [H]
      _ = _ := by rw [interval_kernel]; split_ifs with h <;> simp [h]
  simp only [hterm]
  simp

end CrossOddtown

