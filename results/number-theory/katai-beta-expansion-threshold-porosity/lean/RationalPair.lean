import Between
namespace Katai
lemma rational_pair {q a b x : ℝ} {ta tb : Bool}
    (ha : Admissible q a) (hb : Admissible q b) (ab : a < b)
    (hx : x ∈ agreement q a b ta tb) :
    ∃ r s : ℚ, Admissible q r ∧ Admissible q s ∧ (r:ℝ) < s ∧
      x ∈ agreement q r s true true := by
  obtain ⟨r,ar,rb⟩ := exists_rat_btwn ab
  obtain ⟨s,rs,sb⟩ := exists_rat_btwn rb
  refine ⟨r,s,⟨ha.1.trans ar.le,rb.le.trans hb.2⟩,
    ⟨ha.1.trans (ar.trans rs).le,sb.le.trans hb.2⟩,rs,hx.1,?_⟩
  intro n
  exact (between_agree hx ar rb true n).symm.trans (between_agree hx (ar.trans rs) sb true n)
end Katai
