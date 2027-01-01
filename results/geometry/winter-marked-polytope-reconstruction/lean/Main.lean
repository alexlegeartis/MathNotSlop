import Chart
import FrameConstruct
import Stiemke
import BeneathBeyond
import Congruence

namespace Winter

/-- Winter Question 5.12: a finite labelled edge graph, fixed squared
    edge lengths and fixed squared vertex-mark radii determine finitely many
    marked convex realizations, without the face lattice or a bound on the
    ambient dimension. The Gram encoding is exactly marked congruence. -/
theorem winter_q5_12 (sab : SabitovInput) (pc : PlaneCoordinatesInput)
    (co : CyclicOrderInput) (cauchy : CauchyInput)
    {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) (A : V → ℝ) (L : V → V → ℝ) :
    (Realizations E A L).Finite :=
  winter_finitedness sab (polygon_chart pc co) cauchy E A L

/-- Winter Question 5.13: exact marked uniqueness for a mark in a nonempty
    face of intrinsic codimension at most two. The competing mark is
    unrestricted; the ambient dimensions may differ. -/
theorem winter_q5_13 (int : WinterInteriorInput) (fac : WinterFacetInput)
    (rp : RidgePairInput) (op : OrthogonalProjectionInput)
    (fs : FacetSpanInput) (rs : RidgeSpanInput) (vf : VertexFacetsInput)
    (st : StiemkeInput) (bb : BeneathBeyondSourceInput)
    {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    (p : V → Pt d) (q : V → Pt e) (F : Finset V)
    (hp : IsPoly p) (hq : IsPoly q) (hf : SameFaces p q)
    (hcodim : F=Finset.univ ∨ Facet q F ∨ Ridge q F) (hr : RelIntZero q F)
    (rad : ∀ i, r2 (p i)=r2 (q i))
    (hedge : ∀ i j, Edge q i j → d2 (p i) (p j)=d2 (q i) (q j)) :
    gram p=gram q :=
  winter_uniqueness int fac (ridge_structure rp op fs rs) vf
    (relint_from_stiemke st) (beneath_beyond_adapter bb)
    p q F hp hq hf hcodim hr rad hedge

/-- The literal geometric conclusion, including an isometry of the joint
    marked spans that sends vertices to their corresponding labels. -/
theorem winter_q5_13_marked (int : WinterInteriorInput) (fac : WinterFacetInput)
    (rp : RidgePairInput) (op : OrthogonalProjectionInput)
    (fs : FacetSpanInput) (rs : RidgeSpanInput) (vf : VertexFacetsInput)
    (st : StiemkeInput) (bb : BeneathBeyondSourceInput)
    {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    (p : V → Pt d) (q : V → Pt e) (F : Finset V)
    (hp : IsPoly p) (hq : IsPoly q) (hf : SameFaces p q)
    (hcodim : F=Finset.univ ∨ Facet q F ∨ Ridge q F) (hr : RelIntZero q F)
    (rad : ∀ i, r2 (p i)=r2 (q i))
    (hedge : ∀ i j, Edge q i j → d2 (p i) (p j)=d2 (q i) (q j)) :
    ∃ f : markedSpan p ≃ markedSpan q,
      f (spanZero p)=spanZero q ∧ (∀ i, f (spanVertex p i)=spanVertex q i) ∧
      ∀ a b, d2 a.1 b.1=d2 (f a).1 (f b).1 :=
  gram_isometry p q (winter_q5_13 int fac rp op fs rs vf st bb p q F hp hq hf hcodim hr rad hedge)

#print axioms winter_q5_12
#print axioms winter_q5_13
#print axioms winter_q5_13_marked
#print axioms finite_radical_height
#print axioms suspension_closed
#print axioms suspension_volumes
#print axioms finite_heights
#print axioms cyclic_code_determines
#print axioms finite_polygon_dist
#print axioms winter_finitedness
#print axioms gram_isometry
#print axioms polygon_chart
#print axioms ridge_structure
#print axioms relint_from_stiemke
#print axioms beneath_beyond_adapter
#print axioms ordered_ridge
#print axioms winter_uniqueness
end Winter
