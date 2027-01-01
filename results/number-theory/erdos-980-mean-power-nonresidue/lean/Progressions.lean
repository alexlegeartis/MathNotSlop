import Residues
import Mathlib.Data.Nat.Totient

namespace Erd980

/-- The nonzero residue-class representatives used by the source. -/
def Reduced (M a : ℕ) : Prop := 0 < a ∧ a < M ∧ Nat.Coprime a M

def classDegree (k a : ℕ) : ℕ := Nat.gcd (a-1) k

def inClass (M a p : ℕ) : Prop := p % M = a

lemma class_gcd {k M a p : ℕ} (hkM : k ∣ M) (ha : 0 < a) (hp : inClass M a p) :
    Nat.gcd (p-1) k = classDegree k a := by
  obtain ⟨r, hr⟩ := hkM
  have he : p = M * (p/M) + a := by
    have h := Nat.mod_add_div p M
    rw [inClass] at hp
    omega
  have he' : p-1 = M * (p/M) + (a-1) := by omega
  rw [he', hr, mul_assoc, add_comm, classDegree, Nat.gcd_add_mul_left_left]

lemma class_dvd_pred {k M a p : ℕ} (hkM : k ∣ M) (ha : 0 < a) (hp : inClass M a p) :
    classDegree k a ∣ p-1 := by
  rw [← class_gcd hkM ha hp]
  exact Nat.gcd_dvd_left _ _

lemma class_mod_one {k M a p : ℕ} (hkM : k ∣ M) (ha : 0 < a) (hp : inClass M a p)
    (hd : 1 < classDegree k a) : p % classDegree k a = 1 := by
  have hpos : 0 < p := by
    rw [inClass] at hp
    by_contra! h
    have hp0 : p=0 := by omega
    simp [hp0] at hp
    omega
  obtain ⟨r, hr⟩ := class_dvd_pred hkM ha hp
  have he : p = classDegree k a * r + 1 := by omega
  rw [he, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hd]

lemma least_in_class {k M a p : ℕ} [Fact p.Prime] (hk : k ≠ 0) (hkM : k ∣ M)
    (ha : 0 < a) (hp : inClass M a p) : least k p = least (classDegree k a) p := by
  rw [← class_gcd hkM ha hp]
  exact least_gcd hk

lemma least_ineligible {k M a p : ℕ} [Fact p.Prime] (hk : k ≠ 0) (hkM : k ∣ M)
    (ha : 0 < a) (hp : inClass M a p) (hd : classDegree k a = 1) : least k p = 0 := by
  rw [least_eq_zero_iff hk, class_gcd hkM ha hp, hd]

lemma least_eligible {k M a p : ℕ} [Fact p.Prime] (hk : k ≠ 0) (hkM : k ∣ M)
    (ha : 0 < a) (hp : inClass M a p) (hd : 1 < classDegree k a) :
    2 ≤ least k p ∧ Nat.Prime (least k p) := by
  have hex : ∃ n, ¬Residue k p n := (exists_nonresidue_iff hk).mpr (class_gcd hkM ha hp ▸ hd)
  exact ⟨least_two_le hk hex, least_prime hk hex⟩

/-- Elliott's restricted convention. -/
noncomputable def Elliott (d p : ℕ) : ℕ := if p % d = 1 then least d p else 0

lemma elliott_reduction {k M a p : ℕ} [Fact p.Prime] (hk : k ≠ 0) (hkM : k ∣ M)
    (ha : 0 < a) (hp : inClass M a p) (hd : 1 < classDegree k a) :
    least k p = Elliott (classDegree k a) p := by
  rw [Elliott, if_pos (class_mod_one hkM ha hp hd)]
  exact least_in_class hk hkM ha hp

lemma least_lt_prime {k p : ℕ} [Fact p.Prime] : least k p < p := by
  classical
  by_cases h : ∃ n, ¬Residue k p n
  · obtain ⟨n, hn⟩ := h
    have h : ∃ n, ¬Residue k p n := ⟨n, hn⟩
    let m := (n : ZMod p).val
    have hm : ¬Residue k p m := by
      rintro ⟨x, hx⟩
      exact hn ⟨x, hx.trans (ZMod.natCast_zmod_val (n : ZMod p))⟩
    have hmin : least k p ≤ m := by
      rw [least, dif_pos h]
      exact Nat.find_min' h hm
    exact hmin.trans_lt (ZMod.val_lt (n : ZMod p))
  · simp only [least, dif_neg h]
    exact (Fact.out : p.Prime).pos

end Erd980
