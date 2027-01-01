import Formula
import Trace
import Mathlib.Algebra.Polynomial.Coeff
open Finset
open scoped BigOperators Classical
namespace FQ
noncomputable section
variable {α R : Type*} [DecidableEq α]

/-- Internal V-role draft for extracting literal rank counts from a
polynomial identity, independently checked in this module. -/
lemma coeff_rank_family (U : Fam α) (k : ℕ) :
    (rankP U (Polynomial.X : Polynomial ℤ)).coeff k =
      ((U.filter (fun a => a.card = k)).card : ℤ) := by
  rw [rankP,Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow,eq_comm (a := k)]
  rw [← Finset.sum_filter]
  simp

lemma rank_eq_of_rankP {U V : Fam α}
    (h : rankP U (Polynomial.X : Polynomial ℤ)=rankP V (Polynomial.X : Polynomial ℤ)) (k : ℕ) :
    (U.filter (fun a => a.card=k)).card=(V.filter (fun a => a.card=k)).card := by
  have e:=congrArg (fun p : Polynomial ℤ=>p.coeff k) h
  simpa only [coeff_rank_family,Int.ofNat_inj] using e

lemma short_card_sum (X : Finset α) (t : ℕ) (ht : t≤X.card) :
    (short X t).card=∑ i∈range t,X.card.choose i := by
  by_cases h : t=0
  · subst t; simp [short]
  · have E : short X t=small X (t-1) := by
      ext a
      simp only [short,mem_filter,mem_powerset,mem_small]
      constructor <;> rintro ⟨ha,hc⟩ <;> exact ⟨ha,by omega⟩
    rw [E,small_card X (t-1) (by omega),show t-1+1=t by omega]

lemma rankP_all [CommRing R] (X : Finset α) (z : R) :
    rankP X.powerset z=(1+z)^X.card := by
  rw [rankP,sum_powerset_apply_card (x:=X) (fun n=>z^n)]
  have E := add_pow z (1:R) X.card
  rw [add_comm z 1] at E
  simpa [nsmul_eq_mul,mul_comm] using E.symm

lemma rankP_compl [CommRing R] {X : Finset α} {F : Fam α} (hF : On X F) (z : R) :
    rankP F z+rankP (compl X F) z=(1+z)^X.card := by
  have H : F∪compl X F=X.powerset := by
    ext a
    simp only [mem_union,mem_compl,mem_powerset]
    constructor
    · rintro (ha|⟨ha,-⟩)
      · exact mem_powerset.mp (hF ha)
      · exact ha
    · intro ha
      by_cases h : a∈F
      · exact Or.inl h
      · exact Or.inr ⟨ha,h⟩
  have hd : Disjoint F (compl X F) := disjoint_left.mpr fun a ha hb=>(mem_compl.mp hb).2 ha
  unfold rankP
  rw [← sum_union hd,H]
  exact rankP_all X z

theorem trace_complement_formula [CommRing R] {X : Finset α} {F : Fam α} {t l : ℕ}
    (hF : On X F) (ht : t≤X.card) (hl : l≤t) (h : Avoid X F t l)
    (hcard : F.card=(short X t).card) (z : R) :
    rankP (compl X F) z=z^l * ∑ k∈range (X.card-t+1),(z-1)^k*(coefficient X.card (X.card-t) l k:R) :=
  (avoid_maxCube hF ht hl h hcard).rankP_formula z

theorem trace_rank_formula [CommRing R] {X : Finset α} {F : Fam α} {t l : ℕ}
    (hF : On X F) (ht : t≤X.card) (hl : l≤t) (h : Avoid X F t l)
    (hcard : F.card=(short X t).card) (z : R) :
    rankP F z=(1+z)^X.card-z^l * ∑ k∈range (X.card-t+1),(z-1)^k*(coefficient X.card (X.card-t) l k:R) := by
  have H:=rankP_compl hF z
  rw [trace_complement_formula hF ht hl h hcard z] at H
  exact eq_sub_of_add_eq H

#print axioms coeff_rank_family
#print axioms trace_rank_formula
#print axioms trace_complement_formula
end
end FQ
