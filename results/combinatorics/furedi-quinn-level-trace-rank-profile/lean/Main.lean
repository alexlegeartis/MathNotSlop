import Rank
import Cut
import Unique
open Finset
open scoped BigOperators Classical
namespace FQ
noncomputable section
variable {α R : Type*} [LinearOrder α]

/-- The literal original maximum-family question, including the endpoint t=0. -/
theorem maximum_rank_eq {X : Finset α} {F G : Fam α} {t l : ℕ}
    (ht : t≤X.card) (hl : l≤t) (hF : Maximum X F t l) (hG : Maximum X G t l) (j : ℕ) :
    (F.filter (fun a=>a.card=j)).card=(G.filter (fun a=>a.card=j)).card := by
  obtain ⟨hFon,hFa,hFc⟩:=(maximum_iff_card ht hl).mp hF
  obtain ⟨hGon,hGa,hGc⟩:=(maximum_iff_card ht hl).mp hG
  apply rank_eq_of_rankP (k:=j)
  rw [trace_rank_formula hFon ht hl hFa hFc,trace_rank_formula hGon ht hl hGa hGc]

/-- The rank sizes of any maximum avoiding family agree with those of
the original ordered pattern model (l ones, followed by t-l zeros,
excluded as a subsequence). -/
theorem question1 {X : Finset α} {F : Fam α} {t l : ℕ}
    (ht : t≤X.card) (hl : l≤t) (hF : Maximum X F t l) (j : ℕ) :
    (F.filter (fun a=>a.card=j)).card=((printedModel X t l).filter (fun a=>a.card=j)).card := by
  rw [← sourceModel_eq_printed X t l]
  exact maximum_rank_eq ht hl hF (sourceModel_maximum X t l ht hl) j

theorem maximum_cardinality {X : Finset α} {F : Fam α} {t l : ℕ}
    (ht : t≤X.card) (hl : l≤t) (hF : Maximum X F t l) :
    F.card=∑ i∈range t,X.card.choose i :=
  ((maximum_iff_card ht hl).mp hF).2.2.trans (short_card_sum X t ht)

/-- Explicit binomial rank polynomial, valid over any commutative ring
and thus in particular in ℤ[z]. -/
theorem maximum_complement_formula [CommRing R] {X : Finset α} {F : Fam α} {t l : ℕ}
    (ht : t≤X.card) (hl : l≤t) (hF : Maximum X F t l) (z : R) :
    rankP (compl X F) z=z^l * ∑ k∈range (X.card-t+1),(z-1)^k*
      (∑ j∈range (X.card-t-k+1),(X.card.choose j:R)*((X.card-j-l).choose k:R)) := by
  obtain ⟨hFon,hFa,hFc⟩ := (maximum_iff_card ht hl).mp hF
  rw [trace_complement_formula hFon ht hl hFa hFc]
  simp [coefficient,Int.cast_sum]

theorem maximum_family_formula [CommRing R] {X : Finset α} {F : Fam α} {t l : ℕ}
    (ht : t≤X.card) (hl : l≤t) (hF : Maximum X F t l) (z : R) :
    rankP F z=(1+z)^X.card-z^l * ∑ k∈range (X.card-t+1),(z-1)^k*
      (∑ j∈range (X.card-t-k+1),(X.card.choose j:R)*((X.card-j-l).choose k:R)) := by
  have H := rankP_compl hF.1 z
  rw [maximum_complement_formula ht hl hF z] at H
  exact eq_sub_of_add_eq H

#print axioms question1
#print axioms maximum_rank_eq
#print axioms maximum_cardinality
#print axioms maximum_complement_formula
#print axioms maximum_family_formula
#print axioms sourceModel_maximum
#print axioms sourceModel_eq_printed
#print axioms MaxCube.top_origin_unique
#print axioms MaxCube.origins
#print axioms MaxCube.rank
#print axioms MaxCube.weak_eq
#print axioms chi_ext
#print axioms MaxCube.altRaw
#print axioms MaxCube.altShift
#print axioms MaxCube.shifted_formula_set
#print axioms avoid_zero
end
end FQ
