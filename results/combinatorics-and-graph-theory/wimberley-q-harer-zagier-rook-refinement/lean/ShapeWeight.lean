import ShapeBase
import Aggregate
namespace WQ
open Finset Polynomial
noncomputable section
lemma rank_poly (S : Finset ℕ) :
    ∑ j ∈ S, (X : Polynomial ℝ) ^ above S j = qnumP S.card := by
  unfold above qnumP
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => (lt_irrefl a) (ha a h)
    have he : (insert a s).filter (fun k => a<k) = s := by
      rw [filter_insert,if_neg (lt_irrefl _),filter_true_of_mem ha]
    rw [sum_insert hn,he,card_insert_of_notMem hn,sum_range_succ,← ih,add_comm]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [filter_insert,if_neg (ha j hj).not_gt]

lemma shape_row_poly {s m : ℕ} {p : Board} (hg : Good s m p) :
    ∑ j ∈ range m \ used p, (X : Polynomial ℝ) ^ cost ((m,j)::p) =
      X^(m-(p.length+1))*qnumP (m-p.length)*X^cost p := by
  have H : (range m \ used p).card = m-p.length := by
    rw [card_sdiff_of_subset (used_subset hg),card_range,used_card hg]
  calc
    _ = ∑ j ∈ range m \ used p, (X^(m-(p.length+1))*X^cost p) *
        X^above (range m \ used p) j := by
      apply sum_congr rfl
      intro j hj
      simp only [cost,pow_add]
      ac_rfl
    _ = _ := by
      rw [← mul_sum,rank_poly,H]
      ac_rfl

def shapeProduct : List ℕ → Polynomial ℝ
| [] => 1
| m::ms => X^(m-(ms.length+1))*qnumP (m-ms.length)*shapeProduct ms

def shapePoly (s w : ℕ) (l : List ℕ) : Polynomial ℝ :=
  ∑ p ∈ byShape s w l, X^cost p
lemma shape_count {s w : ℕ} {l : List ℕ} (h : ShapeGood s w l) :
    shapePoly s w l = shapeProduct l := by
  induction l generalizing w with
  | nil => simp [shapePoly,byShape_nil,shapeProduct,cost]
  | cons m l ih =>
    rcases h with ⟨hs,hw,hl⟩
    rw [shapePoly,byShape_cons hs hw,sum_addRow,shapeProduct,← ih hl,shapePoly,mul_sum]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hg,he⟩ := byShape_iff.mp hp
    have H := congrArg List.length he
    simp only [List.length_map] at H
    simpa only [H] using shape_row_poly hg

lemma shape_partition (r t s : ℕ) :
    allPlacements r t s = (shapes s (s+t) r).biUnion (byShape s (s+t)) := by
  ext p
  rw [all_iff,mem_biUnion]
  constructor
  · rintro ⟨hg,hr⟩
    exact ⟨p.map Prod.fst,shapes_iff.mpr ⟨good_shape hg,by simpa using hr⟩,
      byShape_iff.mpr ⟨hg,rfl⟩⟩
  · rintro ⟨l,hl,hp⟩
    obtain ⟨hg,he⟩ := byShape_iff.mp hp
    have H := congrArg List.length he
    simp only [List.length_map] at H
    exact ⟨hg,H.trans (shapes_iff.mp hl).2⟩

lemma all_shape_poly (r t s : ℕ) :
    allPoly r t s = ∑ l ∈ shapes s (s+t) r, shapeProduct l := by
  calc
    _ = ∑ p ∈ allPlacements r t s, (X : Polynomial ℝ)^cost p := by
      unfold allPoly
      apply sum_congr rfl
      intro p hp
      obtain ⟨hg,hr⟩ := all_iff.mp hp
      have H := cost_eq hg
      rw [hr] at H
      rw [show uncancelled p + area p -(r+1).choose 2=cost p by omega]
    _ = ∑ l ∈ shapes s (s+t) r, shapePoly s (s+t) l := by
      rw [shape_partition,sum_biUnion]
      · rfl
      · intro l hl m hm hne
        refine disjoint_left.mpr ?_
        intro p hp hq
        exact hne ((byShape_iff.mp hp).2.symm.trans (byShape_iff.mp hq).2)
    _ = _ := by
      apply sum_congr rfl
      intro l hl
      exact shape_count (shapes_iff.mp hl).1

lemma original_identity (n s : ℕ) :
    ∑ l ∈ shapes s (s+n) n, shapeProduct l =
      ∑ k ∈ range (min n s+1), squareTerm s n k := by
  rw [← all_shape_poly n n s,harer_zagier]
end
end WQ
