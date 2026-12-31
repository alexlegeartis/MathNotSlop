import ProfileUpper
import Mathlib.Data.Nat.Log
open scoped BigOperators
open Finset Matrix
namespace CrossOddtown

variable {F : Type*} [Field F]

theorem bcount_zero_iff {k : ℕ} (P : Part k) : bcount P = 0 ↔ P = ⊥ := by
  constructor
  · intro hn
    have H (a : Fin k) : P.part a = {a} := by
      apply part_singleton
      intro h
      have hh : P.part a ∈ nonBlocks P := mem_filter.mpr ⟨P.part_mem.mpr (mem_univ _),h⟩
      have he : nonBlocks P = ∅ := card_eq_zero.mp hn
      rw [he] at hh
      exact notMem_empty _ hh
    ext B
    constructor
    · intro hB
      obtain ⟨a,ha⟩ := P.nonempty_of_mem_parts hB
      rw [← P.part_eq_of_mem hB ha, H a]
      exact Finpartition.mem_bot_iff.mpr ⟨a,mem_univ _,rfl⟩
    · intro hB
      obtain ⟨a,_,rfl⟩ := Finpartition.mem_bot_iff.mp hB
      rw [← H a]
      exact P.part_mem.mpr (mem_univ _)
  · rintro rfl
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro B hB
    obtain ⟨a,_,rfl⟩ := Finpartition.mem_bot_iff.mp (mem_filter.mp hB).1
    have hh := (mem_filter.mp hB).2
    simp at hh

noncomputable def degree {k : ℕ} (f : Part k → F) : ℕ := by
  classical
  exact univ.sup (fun P => if coeff f P ≠ 0 then bcount P else 0)

theorem bcount_le_degree {k : ℕ} (f : Part k → F) (P : Part k) (h : coeff f P ≠ 0) :
    bcount P ≤ degree f := by
  classical
  have hh := Finset.le_sup (f := fun Q : Part k => if coeff f Q ≠ 0 then bcount Q else 0)
    (Finset.mem_univ P)
  simpa only [if_pos h, degree] using hh

theorem degree_best {k : ℕ} (f : Part k → F) (h : 0 < degree f) :
    ∃ P, coeff f P ≠ 0 ∧ bcount P = degree f ∧
      (∀ Q, coeff f Q ≠ 0 → bcount Q ≤ bcount P) ∧
      (∀ Q, coeff f Q ≠ 0 → bcount Q = bcount P → nRoles P ≤ nRoles Q) := by
  classical
  let S := univ.filter (fun P : Part k => coeff f P ≠ 0 ∧ bcount P = degree f)
  have hS : S.Nonempty := by
    obtain ⟨P,hP,hval⟩ : ∃ P ∈ (univ : Finset (Part k)),
      degree f = if coeff f P ≠ 0 then bcount P else 0 := by
      have hh := Finset.sup_mem_of_nonempty (f := fun Q : Part k => if coeff f Q ≠ 0 then bcount Q else 0)
        (s := univ) (by exact ⟨⊥,mem_univ _⟩)
      obtain ⟨Q,hQ,hEq⟩ := hh
      exact ⟨Q,hQ,hEq.symm⟩
    have hne : coeff f P ≠ 0 := by
      by_contra hn
      have hz : coeff f P=0 := hn
      simp [hz] at hval
      omega
    exact ⟨P,mem_filter.mpr ⟨hP,hne,by simpa [hne] using hval.symm⟩⟩
  obtain ⟨P,hP,hmin⟩ := Finset.exists_min_image S nRoles hS
  have hh := (mem_filter.mp hP).2
  exact ⟨P,hh.1,hh.2,(fun Q hQ => hh.2 ▸ bcount_le_degree f Q hQ),
    fun Q hQ hQ' => hmin Q (mem_filter.mpr ⟨mem_univ _,hQ,hQ'.trans hh.2⟩)⟩

theorem degree_zero_iff_constant {k : ℕ} (f : Part k → F) :
    degree f = 0 ↔ ∃ z, ∀ P, f P = z := by
  classical
  constructor
  · intro h
    refine ⟨coeff f ⊥,fun P => ?_⟩
    rw [coeff_expansion f P]
    apply Finset.sum_eq_single ⊥
    · intro Q hQ hQ'
      by_contra hne
      have hh := bcount_le_degree f Q hne
      rw [h] at hh
      exact hQ' ((bcount_zero_iff Q).mp (by omega))
    · intro hh
      exact False.elim (hh ((mem_lowerSet _ _).mpr bot_le))
  · rintro ⟨z,hz⟩
    let c : Part k → F := fun Q => if Q=⊥ then z else 0
    have H : ZetaExpansion f c := by
      intro P
      rw [hz P]
      unfold c
      rw [Finset.sum_ite_eq']
      simp
    have hc := coeff_unique f c H
    unfold degree
    apply le_antisymm _ (Nat.zero_le _)
    apply Finset.sup_le
    intro Q hQ
    rw [← hc]
    by_cases h : Q=⊥
    · subst Q
      simp [bcount_zero_iff]
    · simp [c,h]

def Realizes {k p : ℕ} (f : Part k → ZMod p) (m n : ℕ) : Prop :=
  ∃ A : Fin k → Fin m → Finset (Fin n),
    (∀ a, Function.Injective (A a)) ∧ ∀ i, (intersectionSize A i : ZMod p) = f (equalityPart i)

theorem realizes_exists {k p : ℕ} [Fact p.Prime] (f : Part k → ZMod p) (hk : 2 ≤ k) (m : ℕ) :
    ∃ n, Realizes f m n := by
  exact ⟨_, partition_profile_upper hk f (Nat.le_pow_clog (by decide : 1 < 2) m)⟩

noncomputable def minGround {k p : ℕ} [Fact p.Prime] (f : Part k → ZMod p) (hk : 2 ≤ k) (m : ℕ) : ℕ := by
  classical
  exact Nat.find (realizes_exists f hk m)

theorem minGround_realizes {k p : ℕ} [Fact p.Prime] (f : Part k → ZMod p) (hk : 2 ≤ k) (m : ℕ) :
    Realizes f m (minGround f hk m) := by
  classical
  exact Nat.find_spec (realizes_exists f hk m)

theorem minGround_le {k p : ℕ} [Fact p.Prime] (f : Part k → ZMod p) (hk : 2 ≤ k) {m n : ℕ}
    (H : Realizes f m n) : minGround f hk m ≤ n := by
  classical
  exact Nat.find_min' _ H

theorem binaryLabel_lower {k p m n : ℕ} (f : Part k → ZMod p) (hk : 2 ≤ k)
    (H : Realizes f m n) : Nat.clog 2 m ≤ n := by
  obtain ⟨A,hA,_⟩ := H
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  have hh := Fintype.card_le_of_injective (A ⟨0,by omega⟩) (hA ⟨0,by omega⟩)
  simpa using hh

theorem finite_profile_lower {k p m n : ℕ} [Fact p.Prime] (f : Part k → ZMod p)
    (_hk : 2 ≤ k) (hd : 0 < degree f) (H : Realizes f m n) :
    (m/k - 1)^(degree f) ≤ n := by
  obtain ⟨P,hP,hdeg,hmax,hmin⟩ := degree_best f hd
  obtain ⟨A,_,hA⟩ := H
  by_cases hm : 1 ≤ m/k
  · have hb : P.parts.card ≤ k := by simpa using P.card_parts_le_card
    have hmul : P.parts.card*((m/k-1)+1) ≤ m := by
      rw [Nat.sub_add_cancel hm]
      exact (Nat.mul_le_mul_right _ hb).trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self m k)
    rw [← hdeg]
    exact partition_profile_lower_pools P hmul f hP hmax hmin A hA
  · have hz : m/k-1 = 0 := by omega
    simp [hz, Nat.ne_of_gt hd]

theorem finite_profile_upper {k p : ℕ} [Fact p.Prime] (f : Part k → ZMod p) (hk : 2 ≤ k) (m : ℕ) (hm : 0 < m) :
    minGround f hk m ≤ (Fintype.card (Part k) * p)*m^(degree f) + k*Nat.clog 2 m := by
  classical
  have he := partition_profile_upper hk f (Nat.le_pow_clog (by decide : 1<2) m)
  apply (minGround_le f hk he).trans
  apply Nat.add_le_add_right
  calc
    ∑ Q : Part k, (coeff f Q).val * m^(bcount Q) ≤ ∑ _Q : Part k, p*m^(degree f) := by
      apply Finset.sum_le_sum
      intro Q hQ
      by_cases hq : coeff f Q = 0
      · simp [hq]
      · have hv : (coeff f Q).val ≤ p := (ZMod.val_lt _).le
        exact Nat.mul_le_mul hv (Nat.pow_le_pow_right hm (bcount_le_degree f Q hq))
    _ = _ := by simp [Nat.mul_assoc]

end CrossOddtown

