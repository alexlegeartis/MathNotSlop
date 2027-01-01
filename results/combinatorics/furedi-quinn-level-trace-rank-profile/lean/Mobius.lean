import Shift
open Finset
open scoped BigOperators Classical
namespace FQ
noncomputable section
variable {α : Type*} [DecidableEq α]

/-- Boolean-lattice alternating difference over all extensions of T. -/
def mob (X : Finset α) (f : Finset α→ℤ) (T : Finset α) : ℤ :=
  ∑ S∈(X\T).powerset,(-1:ℤ)^S.card*f (T∪S)

lemma mob_base (X T : Finset α) (f : Finset α→ℤ) (x : α) (hx : x∉X) (hT : T⊆X) :
    mob (insert x X) f T=mob X f T-mob X (fun S=>f (insert x S)) T := by
  have hxT := notMem_mono hT hx
  have E : insert x X\T=insert x (X\T) := by
    ext y
    by_cases hy:y=x
    · subst y; simp [hxT]
    · simp [hy]
  unfold mob
  rw [E,sum_powerset_insert (notMem_mono sdiff_subset hx)]
  have H : (∑ S∈(X\T).powerset,(-1:ℤ)^(insert x S).card*f (T∪insert x S)) =
      -(∑ S∈(X\T).powerset,(-1:ℤ)^S.card*f (insert x (T∪S))) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro S hS
    have Hs := notMem_mono ((mem_powerset.mp hS).trans sdiff_subset) hx
    rw [card_insert_of_notMem Hs,pow_succ,union_insert]
    ring
  rw [H]
  ring

lemma mob_insert (X T : Finset α) (f : Finset α→ℤ) (x : α) (hx : x∉X) :
    mob (insert x X) f (insert x T)=mob X (fun S=>f (insert x S)) T := by
  have E : insert x X\insert x T=X\T := by
    ext y
    by_cases hy:y=x
    · subst y; simp [hx]
    · simp [hy]
  unfold mob
  rw [E]
  apply sum_congr rfl
  intro S hS
  rw [insert_union]

lemma mob_sum (X : Finset α) (f : Finset α→ℤ) :
    (∑ T∈X.powerset,mob X f T)=f ∅ := by
  induction X using Finset.induction_on generalizing f with
  | empty => simp [mob]
  | insert x X hx ih =>
    rw [sum_powerset_insert hx]
    have H0 : (∑ T∈X.powerset,mob (insert x X) f T) =
        ∑ T∈X.powerset,(mob X f T-mob X (fun S=>f (insert x S)) T) := by
      exact sum_congr rfl fun T hT=>mob_base X T f x hx (mem_powerset.mp hT)
    have H1 : (∑ T∈X.powerset,mob (insert x X) f (insert x T)) =
        ∑ T∈X.powerset,mob X (fun S=>f (insert x S)) T := by
      exact sum_congr rfl fun T hT=>mob_insert X T f x hx
    rw [H0,H1,sum_sub_distrib,sub_add_cancel,ih]

lemma mob_origins (X : Finset α) (U : Fam α) (T : Finset α) (l k : ℕ) :
    mob X (fun D=>shifted (origins U D) l k) T=altShift (X\T) (origins U T) l k := by
  unfold mob altShift
  apply sum_congr rfl
  intro S hS
  have hd : Disjoint T S := disjoint_left.mpr fun x hx hy=>(mem_sdiff.mp (mem_powerset.mp hS hy)).2 hx
  rw [origins_comp U hd]

lemma MaxCube.altShift_zero {X : Finset α} {U : Fam α} {r l k : ℕ}
    (h : MaxCube X U r l) (hk : r<k) : FQ.altShift X U l k=0 := by
  unfold FQ.altShift
  apply sum_eq_zero
  intro d hd
  have HH : shifted (FQ.origins U d) l k=0 := by
    unfold shifted
    apply sum_eq_zero
    intro a ha
    have hr := h.rank (cube_bottom (mem_origins.mp ha))
    have HH : a.card-l<k := by omega
    simp [Nat.choose_eq_zero_of_lt HH]
  simp [HH]

lemma MaxCube.mob_formula {X : Finset α} {U : Fam α} {r l k : ℕ}
    (h : MaxCube X U r l) (hk : k≤r) (T : Finset α) (hTX : T⊆X) :
    mob X (fun D=>shifted (FQ.origins U D) l k) T =
      if T.card≤r-k then ((X.card-T.card-l).choose k:ℤ) else 0 := by
  rw [mob_origins]
  by_cases hT : T.card≤r-k
  · rw [if_pos hT]
    have HH : T.card≤r := by omega
    have H := h.origins hTX HH
    have hK : k≤r-T.card := by omega
    rw [H.altShift hK,card_sdiff_of_subset hTX]
  · rw [if_neg hT]
    by_cases hTr : T.card≤r
    · exact (h.origins hTX hTr).altShift_zero (by omega)
    · have Hsub : strong U⊆X.powerset.filter (fun d=>d.card≤r) := by rw [h.strong_eq]; exact Subset.rfl
      have hO : FQ.origins U T=∅ := no_direction_large Hsub (by omega)
      rw [hO]; simp [FQ.altShift,shifted,FQ.origins]

lemma MaxCube.shifted_formula_set {X : Finset α} {U : Fam α} {r l k : ℕ}
    (h : MaxCube X U r l) (hk : k≤r) :
    shifted U l k=∑ T∈small X (r-k), ((X.card-T.card-l).choose k:ℤ) := by
  have E := mob_sum X (fun D=>shifted (FQ.origins U D) l k)
  simp only [origins_empty] at E
  rw [← E,small,sum_filter]
  exact sum_congr rfl fun T hT=>h.mob_formula hk T (mem_powerset.mp hT)

#print axioms mob_sum
#print axioms MaxCube.shifted_formula_set
end
end FQ
