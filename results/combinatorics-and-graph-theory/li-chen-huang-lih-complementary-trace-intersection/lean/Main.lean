import Straight
namespace Trace
-- Literal m-indexed formulation: the first block is Fin n and the remainder is Fin (m-n).
-- The relabeling to Fin m preserves all set intersections and cardinalities.
theorem problem12_original (L : Lovasz) {m n k c d : ℕ}
    (hm : n<m) (hk : k≤n) (hn : n<2*k-3) (hcd : d<c) (hck : c<k) (hc : c+d=n)
    (S : Finset (Available n (m-n) k c d)) :
    let s:=m-n
    let a:=k-c
    let b:=k-d
    (s<a+b → (ActualMax S ↔ S=Finset.univ) ∧ (ActualMax S → S.card=n.choose d*(s.choose a+s.choose b))) ∧
    (s=a+b → (ActualMax S ↔ ActualPairPick S) ∧ (ActualMax S → S.card=n.choose d*s.choose b)) ∧
    (a+b<s → s<2*b →
      (ActualMax S ↔ S=Finset.univ.filter (fun w : Available n s k c d => w.val.toLeft.card=d)) ∧
      (ActualMax S → S.card=n.choose d*s.choose b)) ∧
    (2*b≤s →
      (ActualMax S ↔
        (myFormula n d s a b≤mxFormula n d s a b ∧ ∃ i : Fin n,S=actualStar (Sum.inl i)) ∨
        (mxFormula n d s a b≤myFormula n d s a b ∧ ∃ j : Fin s,S=actualStar (Sum.inr j))) ∧
      (ActualMax S → (S.card:ℝ)=max (mxFormula n d s a b) (myFormula n d s a b))) :=
  problem12 L (by omega) hk hn hcd hck hc S
end Trace
#print axioms Trace.choiceEquiv
#print axioms Trace.card_collect
#print axioms Trace.valid_iff
#print axioms Trace.max_complete
#print axioms Trace.small_class
#print axioms Trace.boundary_class
#print axioms Trace.rchoose_exists
#print axioms Trace.ratio_strict
#print axioms Trace.expansion
#print axioms Trace.middle_class
#print axioms Trace.rcChord
#print axioms Trace.shadow_chord
#print axioms Trace.connected_disj
#print axioms Trace.weighted_trace
#print axioms Trace.strict_binary_expansion
#print axioms Trace.interior_by_Q
#print axioms Trace.exterior_by_QZ
#print axioms Trace.large_class
#print axioms Trace.lift_max
#print axioms Trace.literal_pairPick
#print axioms Trace.complementary_classification
#print axioms Trace.problem12
#print axioms Trace.problem12_original
#print axioms Trace.straightEquiv
#print axioms Trace.trace_relabel
#print axioms Trace.straight_max
#print axioms Trace.straight_pair
#print axioms Trace.problem12_straight
