import Moments
import Mathlib.Data.Nat.Choose.Vandermonde
open Finset
open scoped BigOperators Classical
namespace FQ
noncomputable section
variable {α : Type*} [DecidableEq α]

def shifted (U : Fam α) (l k : ℕ) : ℤ := ∑ a∈U, ((a.card-l).choose k:ℤ)
def altShift (X : Finset α) (U : Fam α) (l k : ℕ) : ℤ :=
  ∑ d∈X.powerset,(-1:ℤ)^d.card*shifted (origins U d) l k

lemma choose_split (m l k : ℕ) :
    ((m+l).choose k:ℤ)=∑ j∈range (k+1), (l.choose (k-j):ℤ)*(m.choose j:ℤ) := by
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  apply sum_congr rfl
  intro j hj
  ring

lemma raw_expand (U : Fam α) (l k : ℕ) (H : ∀ a∈U,l≤a.card) :
    raw U k=∑ j∈range (k+1),(l.choose (k-j):ℤ)*shifted U l j := by
  unfold raw shifted
  have E (a : Finset α) (ha : a∈U) :
      (a.card.choose k:ℤ)=∑ j∈range (k+1),(l.choose (k-j):ℤ)*((a.card-l).choose j:ℤ) := by
    have H' := choose_split (a.card-l) l k
    rwa [Nat.sub_add_cancel (H a ha)] at H'
  rw [sum_congr rfl E,Finset.sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [mul_sum]

lemma altRaw_expand (X : Finset α) (U : Fam α) (l k : ℕ) (H : ∀ a∈U,l≤a.card) :
    altRaw X U k=∑ j∈range (k+1),(l.choose (k-j):ℤ)*altShift X U l j := by
  unfold altRaw altShift
  have E (d : Finset α) (hd : d∈X.powerset) :
      (-1:ℤ)^d.card*raw (origins U d) k =
        ∑ j∈range (k+1),(-1:ℤ)^d.card*((l.choose (k-j):ℤ)*shifted (origins U d) l j) := by
    rw [raw_expand (origins U d) l k (fun a ha=>H a (cube_bottom (mem_origins.mp ha))),mul_sum]
  rw [sum_congr rfl E,Finset.sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  ring

lemma MaxCube.altShift {X : Finset α} {U : Fam α} {r l k : ℕ}
    (h : MaxCube X U r l) (hk : k≤r) :
    FQ.altShift X U l k=((X.card-l).choose k:ℤ) := by
  have hl : l≤X.card := le_trans h.lle (Nat.sub_le _ _)
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have E:=altRaw_expand X U l k (fun a ha=>(h.rank ha).1)
    rw [h.altRaw hk] at E
    have E' := choose_split (X.card-l) l k
    rw [Nat.sub_add_cancel hl] at E'
    rw [sum_range_succ] at E E'
    simp only [Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,one_mul] at E E'
    have EE : (∑ j∈range k,(l.choose (k-j):ℤ)*FQ.altShift X U l j) =
        ∑ j∈range k,(l.choose (k-j):ℤ)*((X.card-l).choose j:ℤ) := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [ih j hj' (hj'.le.trans hk)]
    rw [EE] at E
    omega

lemma MaxCube.shifted_zero {X : Finset α} {U : Fam α} {r l k : ℕ}
    (h : MaxCube X U r l) (hk : r<k) : shifted U l k=0 := by
  unfold shifted
  apply sum_eq_zero
  intro a ha
  have H := h.rank ha
  have HH : a.card-l<k := by omega
  simp [Nat.choose_eq_zero_of_lt HH]

#print axioms MaxCube.altShift
end
end FQ
