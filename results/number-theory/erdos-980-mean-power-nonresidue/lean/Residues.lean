import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Prime.Basic

namespace Erd980

open Finset

/-- Actual kth power residue in the finite residue ring (zero is a residue). -/
def Residue (k p n : ℕ) : Prop := ∃ x : ZMod p, x^k = (n : ZMod p)

/-- Least positive nonresidue, zero if there is none. For k>0, 0 and 1 are residues. -/
noncomputable def least (k p : ℕ) : ℕ := by
  classical
  exact if h : ∃ n, ¬ Residue k p n then Nat.find h else 0

lemma residue_zero (k p : ℕ) (hk : k ≠ 0) : Residue k p 0 := by
  exact ⟨0, by simp [hk]⟩

lemma residue_one (k p : ℕ) : Residue k p 1 := ⟨1, by simp⟩

lemma residue_mul (k p m n : ℕ) (hm : Residue k p m) (hn : Residue k p n) :
    Residue k p (m*n) := by
  obtain ⟨x, hx⟩ := hm
  obtain ⟨y, hy⟩ := hn
  exact ⟨x*y, by rw [mul_pow, hx, hy, Nat.cast_mul]⟩

lemma least_nonresidue {k p : ℕ} (h : ∃ n, ¬ Residue k p n) : ¬ Residue k p (least k p) := by
  classical
  simpa [least, dif_pos h] using Nat.find_spec h

lemma least_minimal {k p : ℕ} {m : ℕ} (h : ∃ n, ¬ Residue k p n) (hm : m < least k p) :
    Residue k p m := by
  classical
  by_contra hn
  have hh := Nat.find_min' h hn
  rw [least, dif_pos h] at hm
  omega

lemma least_zero_of_all_residue {k p : ℕ} (h : ∀ n, Residue k p n) : least k p = 0 := by
  classical
  simp [least, not_exists.mpr (fun n => not_not.mpr (h n))]

lemma least_two_le {k p : ℕ} (hk : k ≠ 0) (h : ∃ n, ¬ Residue k p n) : 2 ≤ least k p := by
  have hn := least_nonresidue h
  by_contra! hsmall
  have hh : least k p = 0 ∨ least k p = 1 := by omega
  rcases hh with hh | hh
  · exact hn (hh ▸ residue_zero k p hk)
  · exact hn (hh ▸ residue_one k p)

lemma least_prime {k p : ℕ} (hk : k ≠ 0) (h : ∃ n, ¬ Residue k p n) : Nat.Prime (least k p) := by
  by_contra hnp
  obtain ⟨m, n, hm, hn, hmn⟩ := (Nat.not_prime_iff_exists_mul_eq (least_two_le hk h)).mp hnp
  have hmt : m < least k p := by nlinarith
  have hnt : n < least k p := by nlinarith
  exact least_nonresidue h (hmn ▸ residue_mul k p m n (least_minimal h hmt) (least_minimal h hnt))

section Group

variable {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]

/-- For a finite cyclic group, the k-power and gcd(k,|G|)-power images coincide. -/
lemma power_range_gcd (k : ℕ) :
    (powMonoidHom k : G →* G).range = (powMonoidHom (Nat.gcd (Nat.card G) k) : G →* G).range := by
  let d := Nat.gcd (Nat.card G) k
  apply Subgroup.eq_of_le_of_card_ge
  · intro x hx
    obtain ⟨y, hy⟩ := hx
    obtain ⟨m, hm⟩ := Nat.gcd_dvd_right (Nat.card G) k
    refine ⟨y ^ m, ?_⟩
    change (y ^ m) ^ d = x
    rw [← pow_mul, mul_comm, ← hm]
    exact hy
  · rw [IsCyclic.card_powMonoidHom_range, IsCyclic.card_powMonoidHom_range,
      Nat.gcd_eq_right (Nat.gcd_dvd_left (Nat.card G) k)]

lemma all_power_iff_gcd (k : ℕ) : (powMonoidHom k : G →* G).range = ⊤ ↔
    Nat.gcd (Nat.card G) k = 1 := by
  rw [← Subgroup.index_eq_one, IsCyclic.index_powMonoidHom_range]

end Group

section Prime

variable {p k : ℕ} [Fact p.Prime]

lemma unit_card : Nat.card (ZMod p)ˣ = p-1 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units]

lemma residue_unit_iff (hk : k ≠ 0) (n : ℕ) : Residue k p n ↔
    (n : ZMod p) = 0 ∨ ∃ u : (ZMod p)ˣ, ((u ^ k : (ZMod p)ˣ) : ZMod p) = (n : ZMod p) := by
  constructor
  · rintro ⟨x, hx⟩
    by_cases h : x = 0
    · left
      rw [h, zero_pow hk] at hx
      exact hx.symm
    · exact Or.inr ⟨Units.mk0 x h, hx⟩
  · rintro (h | ⟨u, hu⟩)
    · exact ⟨0, by simp [hk, h]⟩
    · exact ⟨u, hu⟩

lemma residue_gcd (hk : k ≠ 0) (n : ℕ) :
    Residue k p n ↔ Residue (Nat.gcd (p-1) k) p n := by
  have hd : Nat.gcd (p-1) k ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hk))
  have he := power_range_gcd (G := (ZMod p)ˣ) k
  rw [unit_card] at he
  rw [residue_unit_iff hk, residue_unit_iff hd]
  apply or_congr_right
  constructor <;> rintro ⟨u, hu⟩
  · have hh : u^k ∈ (powMonoidHom k : (ZMod p)ˣ →* (ZMod p)ˣ).range := ⟨u,rfl⟩
    rw [he] at hh
    obtain ⟨w, hw⟩ := hh
    exact ⟨w, (congrArg Units.val hw).trans hu⟩
  · have hh : u^(Nat.gcd (p-1) k) ∈ (powMonoidHom (Nat.gcd (p-1) k) : (ZMod p)ˣ →* (ZMod p)ˣ).range := ⟨u,rfl⟩
    rw [← he] at hh
    obtain ⟨w, hw⟩ := hh
    exact ⟨w, (congrArg Units.val hw).trans hu⟩

lemma all_residue_iff (hk : k ≠ 0) : (∀ n, Residue k p n) ↔ Nat.gcd (p-1) k = 1 := by
  rw [← unit_card, ← all_power_iff_gcd (G := (ZMod p)ˣ)]
  constructor
  · intro h
    apply top_unique
    intro u _
    have hh := (residue_unit_iff hk u.val.val).mp (h u.val.val)
    rw [ZMod.natCast_zmod_val] at hh
    rcases hh with h0 | ⟨v,hv⟩
    · exact False.elim (Units.ne_zero u h0)
    · exact ⟨v, Units.ext hv⟩
  · intro h n
    rw [residue_unit_iff hk]
    by_cases hn : (n : ZMod p) = 0
    · exact Or.inl hn
    · let u := Units.mk0 (n : ZMod p) hn
      have hu : u ∈ (powMonoidHom k : (ZMod p)ˣ →* (ZMod p)ˣ).range := h.symm ▸ Subgroup.mem_top u
      obtain ⟨v,hv⟩ := hu
      exact Or.inr ⟨v, congrArg Units.val hv⟩

lemma exists_nonresidue_iff (hk : k ≠ 0) : (∃ n, ¬ Residue k p n) ↔ 1 < Nat.gcd (p-1) k := by
  rw [← not_forall, all_residue_iff hk]
  have hpos := Nat.gcd_pos_of_pos_right (p-1) (Nat.pos_of_ne_zero hk)
  omega

lemma least_gcd (hk : k ≠ 0) : least k p = least (Nat.gcd (p-1) k) p := by
  classical
  unfold least
  simp_rw [residue_gcd (k := k) hk]

lemma least_eq_zero_iff (hk : k ≠ 0) : least k p = 0 ↔ Nat.gcd (p-1) k = 1 := by
  constructor
  · intro h
    by_contra hn
    have ht : 1 < Nat.gcd (p-1) k := by
      have hpos := Nat.gcd_pos_of_pos_right (p-1) (Nat.pos_of_ne_zero hk)
      omega
    have := least_two_le hk ((exists_nonresidue_iff hk).mpr ht)
    omega
  · intro h
    exact least_zero_of_all_residue ((all_residue_iff hk).mpr h)

end Prime

end Erd980
