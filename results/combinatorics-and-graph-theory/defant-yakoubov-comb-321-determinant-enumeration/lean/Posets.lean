import Determinant

namespace DY
open Finset Function
noncomputable section

/-- Naturality and transitivity suffice for a strict finite poset;
naturality in particular excludes loops. -/
structure NaturalPoset (N:ℕ) where
  less:Constraints N
  natural:Natural less
  trans:∀a b c,less a b→less b c→less a c

def Cover {N} (R:Constraints N) (a b:Label N) : Prop :=
  R a b ∧ ¬∃c,R a c ∧ R c b

theorem natural_cover {N} (R:Constraints N) (hR:Natural R) : Natural (Cover R) :=
  fun a b h=>hR a b h.1

/-- In a naturally labeled finite poset, checking lower covers
suffices. The inductive interval shrinks strictly. -/
theorem respect_from_cover {N} (R:Constraints N) (hR:Natural R) (p:Perm N)
    (hc:Respects (Cover R) p) (a b:Label N) (hab:R a b) : p a<p b := by
  by_cases h:∃c,R a c∧R c b
  · obtain ⟨c,hac,hcb⟩:=h
    exact (respect_from_cover R hR p hc a c hac).trans (respect_from_cover R hR p hc c b hcb)
  · exact hc a b ⟨hab,h⟩
termination_by b.val-a.val
decreasing_by
  all_goals
    have h1:=hR a c hac
    have h2:=hR c b hcb
    change a.val<c.val at h1
    change c.val<b.val at h2
    omega

theorem cover_respects_iff {N} (R:Constraints N) (hR:Natural R) (p:Perm N) :
    Respects (Cover R) p↔Respects R p :=
  ⟨fun h a b hab=>respect_from_cover R hR p h a b hab,fun h a b hab=>h a b hab.1⟩

def coverEquiv {N} (P:NaturalPoset N) : GoodPerm P.less ≃ GoodPerm (Cover P.less) where
  toFun p:=⟨p.val,p.prop.1,(cover_respects_iff P.less P.natural p.val).2 p.prop.2⟩
  invFun p:=⟨p.val,p.prop.1,(cover_respects_iff P.less P.natural p.val).1 p.prop.2⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem poset_determinant {N} (P:NaturalPoset N) (hK:Kreweras) :
    (countGood P.less:ℤ)=∑W:Finset (Label N),contribution (Cover P.less) W := by
  unfold countGood
  rw [Fintype.card_congr (coverEquiv P)]
  exact determinant_formula (Cover P.less) (natural_cover P.less P.natural) hK

end
end DY
