import Definitions
namespace Taxicab
open Multiset

theorem weight_two_pos {k : ℕ} (hk : 0 < k) : 0 < weight k 2 := by
  unfold weight
  have := Nat.le_pow (a:=2) hk
  omega

theorem weight_mono (k : ℕ) {a b : ℕ} (h : a ≤ b) :
    weight k a ≤ weight k b := Nat.sub_le_sub_right (Nat.pow_le_pow_left h k) _

theorem weight_four (k : ℕ) : weight k 4 = (2^k+1) * weight k 2 := by
  unfold weight
  have h : 1 ≤ (2:ℕ)^k := by
    have hp : 0 < (2:ℕ)^k := by positivity
    omega
  rw [show (4:ℕ) = 2*2 by decide, mul_pow, Nat.mul_sub, mul_one, add_mul, one_mul]
  omega

theorem card_mul_le_excess (k : ℕ) (s : Multiset ℕ)
    (hs : ∀ i ∈ s, 2 ≤ i) : s.card * weight k 2 ≤ excess k s := by
  induction s using Multiset.induction_on with
  | empty => simp [excess]
  | cons a t ih =>
    have ha := weight_mono k (hs a (mem_cons_self a t))
    have ht := ih (fun i hi => hs i (mem_cons_of_mem hi))
    simp only [card_cons, excess, map_cons, sum_cons, Nat.add_mul, one_mul] at *
    omega

theorem part_card_bound {k E : ℕ} (hk : 0 < k) {s : Multiset ℕ}
    (hs : s ∈ parts k E) : s.card ≤ E / weight k 2 :=
  (Nat.le_div_iff_mul_le (weight_two_pos hk)).2 (hs.2 ▸ card_mul_le_excess k s hs.1)

theorem part_index_bound {k E : ℕ} (hk : 0 < k) {s : Multiset ℕ}
    (hs : s ∈ parts k E) {i : ℕ} (hi : i ∈ s) : i ≤ E + 1 := by
  have hw : weight k i ∈ s.map (weight k) := mem_map.mpr ⟨i, hi, rfl⟩
  have hle : weight k i ≤ E := hs.2 ▸ le_sum_of_mem hw
  have hp : i ≤ i^k := Nat.le_pow hk
  unfold weight at hle
  omega

theorem finite_parts {k E : ℕ} (hk : 0 < k) : (parts k E).Finite := by
  let envelope : Multiset ℕ := E • Multiset.range (E+2)
  apply (Multiset.finite_toSet envelope.powerset).subset
  intro s hs
  change s ∈ envelope.powerset
  apply mem_powerset.mpr
  apply le_iff_count.mpr
  intro i
  by_cases hi : i ∈ s
  · have hir : i ∈ Multiset.range (E+2) := mem_range.mpr (by have := part_index_bound hk hs hi; omega)
    have hpos : 1 ≤ (Multiset.range (E+2)).count i := count_pos.mpr hir
    have hc : s.count i ≤ s.card := count_le_card i s
    have hl := (Nat.le_div_iff_mul_le (weight_two_pos hk)).1 (part_card_bound hk hs)
    have hcard : s.card ≤ E := by
      have hh := Nat.mul_le_mul_left s.card (show 1 ≤ weight k 2 from weight_two_pos hk)
      simpa using hh.trans hl
    have hh := Nat.mul_le_mul_left E hpos
    simp only [envelope, count_nsmul]
    exact (hc.trans hcard).trans (by simpa using hh)
  · simp [count_eq_zero.mpr hi]

theorem finite_limited {k j E : ℕ} (hk : 0 < k) : (limited k j E).Finite :=
  (finite_parts hk).subset (fun _ h => h.1)

theorem finite_repr {k j L : ℕ} (hk : 0 < k) : (reprs k j L).Finite := by
  by_cases h : j ≤ L
  · rw [show L = j + (L-j) by omega, repr_image]
    exact (finite_limited hk).image _
  · have he : reprs k j L = ∅ := by
      ext s
      constructor
      · intro hs
        exact False.elim (h (repr_lower k j L hs))
      · simp
    rw [he]
    exact Set.finite_empty

theorem limited_eq_parts {k j E : ℕ} (hk : 0 < k) (hj : E / weight k 2 ≤ j) :
    limited k j E = parts k E := by
  ext s
  exact ⟨fun h => h.1, fun h => ⟨h, (part_card_bound hk h).trans hj⟩⟩

theorem count_eq {k j E : ℕ} (hk : 0 < k) (hj : E / weight k 2 ≤ j) :
    Pj k j E = P k E := by
  unfold Pj P
  rw [limited_eq_parts hk hj]

end Taxicab
