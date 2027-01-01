import Mobius
import Mathlib.Data.Nat.Choose.Sum
open Finset
open scoped BigOperators Classical
namespace FQ
noncomputable section
variable {α R : Type*} [DecidableEq α]

lemma sum_small_by_card [AddCommMonoid R] (X : Finset α) (r : ℕ) (hr : r≤X.card) (f : ℕ→R) :
    (∑ T∈small X r,f T.card)=∑ j∈range (r+1),X.card.choose j • f j := by
  rw [small,sum_filter]
  rw [sum_powerset_apply_card (x:=X) (fun m=>if m≤r then f m else 0)]
  have HE : (∑ j∈range (X.card+1), X.card.choose j • (if j≤r then f j else 0)) =
      ∑ j∈range (r+1), X.card.choose j • (if j≤r then f j else 0) := by
    symm
    apply sum_subset (range_mono (Nat.succ_le_succ hr))
    intro j hj hj'
    have h : ¬ j≤r := by simpa [mem_range] using hj'
    simp [h]
  rw [HE]
  apply sum_congr rfl
  intro j hj
  rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hj))]

lemma small_card (X : Finset α) (r : ℕ) (hr : r≤X.card) :
    (small X r).card=∑ j∈range (r+1), X.card.choose j := by
  simpa using sum_small_by_card X r hr (fun _=>(1:ℕ))

def coefficient (n r l k : ℕ) : ℤ :=
  ∑ j∈range (r-k+1),(n.choose j:ℤ)*((n-j-l).choose k:ℤ)

lemma MaxCube.shifted_formula {X : Finset α} {U : Fam α} {r l k : ℕ}
    (h : MaxCube X U r l) (hk : k≤r) :
    shifted U l k=coefficient X.card r l k := by
  rw [h.shifted_formula_set hk]
  rw [sum_small_by_card X (r-k) ((Nat.sub_le _ _).trans h.rle) (fun m=>((X.card-m-l).choose k:ℤ))]
  simp only [coefficient,nsmul_eq_mul]

lemma power_recenter [CommRing R] (z : R) (d r : ℕ) (hd : d≤r) :
    z^d=∑ k∈range (r+1),(z-1)^k*(d.choose k:R) := by
  have E := add_pow (z-1) (1:R) d
  rw [sub_add_cancel] at E
  simp only [one_pow,mul_one] at E
  rw [E]
  apply sum_subset (range_mono (Nat.succ_le_succ hd))
  intro k hk hk'
  have H : d<k := by
    simp only [mem_range,not_lt] at hk'
    omega
  simp [Nat.choose_eq_zero_of_lt H]

def rankP [CommRing R] (U : Fam α) (z : R) : R := ∑ a∈U,z^a.card

lemma MaxCube.rankP_formula [CommRing R] {X : Finset α} {U : Fam α} {r l : ℕ}
    (h : MaxCube X U r l) (z : R) :
    rankP U z=z^l * ∑ k∈range (r+1),(z-1)^k*(coefficient X.card r l k:R) := by
  unfold rankP
  have HH (a : Finset α) (ha : a∈U) :
      z^a.card=z^l*(z^(a.card-l)) := by
    rw [← pow_add]
    congr 1
    have H := h.rank ha
    omega
  rw [sum_congr rfl HH,← mul_sum]
  congr 1
  have HE (a : Finset α) (ha : a∈U) :
    z^(a.card-l)=∑ k∈range (r+1),(z-1)^k*((a.card-l).choose k:R) := by
    have H := h.rank ha
    exact power_recenter z _ r (by omega)
  rw [sum_congr rfl HE,sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [← h.shifted_formula (Nat.le_of_lt_succ (mem_range.mp hk))]
  unfold shifted
  push_cast
  rw [mul_sum]

#print axioms MaxCube.rankP_formula
end
end FQ
