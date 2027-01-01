module
public import Finite
public import GlobalScale
@[expose] public section
open scoped Matrix BigOperators
open Matrix Finset Set Polynomial
namespace TetraGeom

abbrev LengthData := Fin 4→Fin 4→ℝ
def ValidLengthData (d : LengthData) : Prop := ∃ P : Tet,edgeSq P=d

/-- Only valid squared labeled lengths are used, so this explicit matrix
depends on the data, not on a choice of previously placed vertices. -/
noncomputable def realizeData (d : LengthData) (h : ValidLengthData d) : Tet :=
  ⟨chol (gramOf d),by
    obtain ⟨P,rfl⟩ := h
    exact ne_of_gt (chol_gram P).2⟩

theorem realize_eq_canonical (P : Tet) (h : ValidLengthData (edgeSq P)) :
    realizeData (edgeSq P) h=canonical P := rfl

/-- Edge-length test as a proposition involving only the two supplied
length arrays and finitely many low-degree root/sign tests. Both
orientation classes are included. Factor-basis and open-cell CAD
inputs are explicit prior algebraic theorems, not bespoke axioms. -/
def DataAccept (alg : FactorBasisExists) (p q : LengthData)
    (hp : ValidLengthData p) (hq : ValidLengthData q) : Prop :=
  ProperAccept (realizeData p hp) (realizeData q hq)
    (chartBases alg (realizeData p hp) (realizeData q hq)) ∨
  ProperAccept (realizeData p hp) (mirror (realizeData q hq))
    (chartBases alg (realizeData p hp) (mirror (realizeData q hq)))

theorem tetrahedral_containment (alg : FactorBasisExists) (cad : CADStack)
    (P Q : Tet) (p q : LengthData) (hp : edgeSq P=p) (hq : edgeSq Q=q) :
    Fits P Q ↔ DataAccept alg p q ⟨P,hp⟩ ⟨Q,hq⟩ := by
  subst p
  subst q
  exact edge_length_test_exists alg cad P Q

theorem data_accept_degree (alg : FactorBasisExists) (p q : LengthData)
    (hp : ValidLengthData p) (hq : ValidLengthData q) :
    ∀ S : Tet, S=realizeData q hq ∨ S=mirror (realizeData q hq) →
    (∀ i j k b d r,r∈projection (chartBases alg (realizeData p hp) S i j k b d) →
        r.natDegree≤8) ∧
    (∀ i j k b d x r,r∈yPolys (chartPoly (realizeData p hp) S i j k b d) x →
        r.natDegree≤2) := by
  intro S _
  exact chart_root_degrees _ _ _

-- Whole claim and independent geometric companions, with kernel axioms.
#print axioms TetraGeom.tetrahedral_containment
#print axioms TetraGeom.data_accept_degree
#print axioms TetraGeom.canonical_fits
#print axioms TetraGeom.proper_accept
#print axioms TetraGeom.optimal_scale
#print axioms TetraGeom.eliminate_translation
#print axioms TetraGeom.minimizer_exposed
#print axioms TetraGeom.proper_fit_charts
end TetraGeom
