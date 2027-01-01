import Maximal
import Mathlib.Tactic.Ring
open Finset
open scoped BigOperators Classical
namespace FQ
noncomputable section
variable {α : Type*} [DecidableEq α]

def chi (X : Finset α) (U : Fam α) : ℤ :=
  ∑ d∈X.powerset, (-1:ℤ)^d.card*(origins U d).card

lemma origins_slice0 (U : Fam α) (x : α) (d : Finset α) (hx : x∉d) :
    slice0 (origins U d) x=origins (slice0 U x) d := by
  ext a
  simp only [mem_slice0,mem_origins,cube_s0]
  simp [hx]
lemma origins_slice1 (U : Fam α) (x : α) (d : Finset α) (hx : x∉d) :
    slice1 (origins U d) x=origins (slice1 U x) d := by
  ext a
  simp only [mem_slice1,mem_origins,cube_s1]
  simp [hx]
lemma origins_free (U : Fam α) (x : α) (d : Finset α) (hx : x∉d) :
    origins U (insert x d)=origins (slice0 U x∩slice1 U x) d := by
  ext a
  simp only [mem_origins,cube_free hx]

lemma origins_card_split (U : Fam α) (x : α) (d : Finset α) (hx : x∉d) :
    (origins U d).card=(origins (slice0 U x) d).card+(origins (slice1 U x) d).card := by
  rw [← origins_slice0 U x d hx,← origins_slice1 U x d hx,add_comm]
  exact (card_memberSubfamily_add_card_nonMemberSubfamily x _).symm

lemma chi_split (X : Finset α) (U : Fam α) (x : α) (hx : x∉X) :
    chi (insert x X) U=chi X (slice0 U x)+chi X (slice1 U x)-chi X (slice0 U x∩slice1 U x) := by
  unfold chi
  rw [sum_powerset_insert hx]
  have h₀ : (∑ d∈X.powerset,(-1:ℤ)^d.card*(origins U d).card) =
      ∑ d∈X.powerset,((-1:ℤ)^d.card*((origins (slice0 U x) d).card+
        (origins (slice1 U x) d).card)) := by
    apply sum_congr rfl
    intro d hd
    rw [origins_card_split U x d (notMem_mono (mem_powerset.mp hd) hx)]
    push_cast
    rfl
  have h₁ : (∑ d∈X.powerset,(-1:ℤ)^(insert x d).card*(origins U (insert x d)).card) =
      ∑ d∈X.powerset,-((-1:ℤ)^d.card*(origins (slice0 U x∩slice1 U x) d).card) := by
    apply sum_congr rfl
    intro d hd
    have H:=notMem_mono (mem_powerset.mp hd) hx
    rw [origins_free U x d H,card_insert_of_notMem H,pow_succ]
    ring
  rw [h₀,h₁,sum_neg_distrib]
  simp only [mul_add,sum_add_distrib]
  ring

lemma chi_empty_family (X : Finset α) : chi X (∅ : Fam α)=0 := by
  simp [chi,origins]

lemma chi_ext (X : Finset α) (U : Fam α) (hU : On X U) (h : Ext U) :
    chi X U = if U.Nonempty then 1 else 0 := by
  induction X using Finset.induction_on generalizing U with
  | empty =>
    have H : U⊆{∅} := by simpa [On] using hU
    rcases subset_singleton_iff.mp H with H|H <;> rw [H] <;> simp [chi]
  | insert x X hx ih =>
    let A:=slice0 U x
    let B:=slice1 U x
    let I:=A∩B
    obtain ⟨ha,hb,hi⟩:=ext_slices U x h
    have hAX : On X A := by simpa [erase_insert hx] using slice0_on hU x
    have hBX : On X B := by simpa [erase_insert hx] using slice1_on hU x
    have hIX : On X I := inter_subset_left.trans hAX
    rw [chi_split X U x hx]
    change chi X A+chi X B-chi X I=_
    rw [ih A hAX ha,ih B hBX hb,ih I hIX hi]
    have hc : B.card+A.card=U.card := card_memberSubfamily_add_card_nonMemberSubfamily x U
    by_cases hA : A.Nonempty
    · have hUn : U.Nonempty := card_pos.mp (by have H := card_pos.mpr hA; omega)
      by_cases hB : B.Nonempty
      · have hI : I.Nonempty := nonempty_inter_of_ext U x h hA hB
        simp [hA,hB,hI,hUn]
      · have hI : ¬I.Nonempty := fun hh=>hB (hh.mono inter_subset_right)
        simp [hA,hB,hI,hUn]
    · have hI : ¬I.Nonempty := fun hh=>hA (hh.mono inter_subset_left)
      by_cases hB : B.Nonempty
      · have hUn : U.Nonempty := card_pos.mp (by have H := card_pos.mpr hB; omega)
        simp [hA,hB,hI,hUn]
      · have hUn : ¬U.Nonempty := by
          intro hUn
          have HA := Nat.eq_zero_of_not_pos (fun H=>hA (card_pos.mp H))
          have HB := Nat.eq_zero_of_not_pos (fun H=>hB (card_pos.mp H))
          have HU := card_pos.mpr hUn
          omega
        simp [hA,hB,hI,hUn]

#print axioms chi_ext
end
end FQ
