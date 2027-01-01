module
public import CAD
public import ChartPoly
public import Congruence
@[expose] public section
open scoped Matrix BigOperators
open Matrix Finset Set Polynomial
namespace TetraGeom

abbrev ChartBasis (P Q : Tet) :=
  ∀ (i j k : Fin 4) (b d : Bool), FactorBasis (augment (chartPoly P Q i j k b d))

noncomputable def chartBases (h : FactorBasisExists) (P Q : Tet) : ChartBasis P Q :=
  fun i j k b d=>Classical.choice (h _ (augment (chartPoly P Q i j k b d))
    (augment_degree (chartPoly_deg P Q i j k b d)))

/-- Finite disjunction over all (host facet, ordered distinct source
vertices, two chart labels) and the finite samples for that chart. -/
def ProperAccept (P Q : Tet) (B : ChartBasis P Q) : Prop :=
  ∃ (i j k : Fin 4) (b d : Bool),j≠k ∧
    ∃ z∈xySamples (chartPoly P Q i j k b d) (B i j k b d),
      ∀ J : Fin 4→Fin 4,evalXY (chartPoly P Q i j k b d J) z.1 z.2≤0

theorem proper_accept (cad : CADStack) (P Q : Tet) (B : ChartBasis P Q) :
    (∃ (R : M),Proper R ∧ ∃ t,setFit P Q R t) ↔ ProperAccept P Q B := by
  rw [proper_fit_charts]
  constructor
  · rintro ⟨i,j,k,b,d,x,y,hjk,hxl,hxh,hyl,hyh,hE⟩
    refine ⟨i,j,k,b,d,hjk,?_⟩
    apply (finite_sign_test cad _ (B i j k b d)).mp
    exact ⟨x,y,⟨hxl,hxh⟩,⟨hyl,hyh⟩,(chartPoly_sign P Q i j k b d x y).mpr hE⟩
  · rintro ⟨i,j,k,b,d,hjk,hacc⟩
    obtain ⟨x,y,hx,hy,hsgn⟩ := (finite_sign_test cad _ (B i j k b d)).mpr hacc
    exact ⟨i,j,k,b,d,x,y,hjk,hx.1,hx.2,hy.1,hy.2,
      (chartPoly_sign P Q i j k b d x y).mp hsgn⟩

/-- All base-axis root calls for every chart have degree at most eight.
All fiber-axis root calls have degree at most two. The statements also
apply to the charts of the reflected source. -/
theorem chart_root_degrees (P Q : Tet) (B : ChartBasis P Q) :
    (∀ i j k b d r,r∈projection (B i j k b d) → r.natDegree≤8) ∧
    (∀ i j k b d x r,r∈yPolys (chartPoly P Q i j k b d) x → r.natDegree≤2) := by
  exact ⟨fun i j k b d _ h=>projection_deg (B i j k b d) h,
    fun i j k b d x _ h=>yPolys_degree (chartPoly_deg P Q i j k b d) x h⟩

def Accept (P Q : Tet) (B : ChartBasis (canonical P) (canonical Q))
    (C : ChartBasis (canonical P) (mirror (canonical Q))) : Prop :=
  ProperAccept (canonical P) (canonical Q) B ∨ ProperAccept (canonical P) (mirror (canonical Q)) C

theorem edge_length_test (cad : CADStack) (P Q : Tet)
    (B : ChartBasis (canonical P) (canonical Q))
    (C : ChartBasis (canonical P) (mirror (canonical Q))) :
    Fits P Q ↔ Accept P Q B C := by
  rw [canonical_fits P Q]
  unfold Fits Accept
  rw [ortho_fit_split,proper_accept cad _ _ B,proper_accept cad _ _ C]

theorem edge_length_test_exists (alg : FactorBasisExists) (cad : CADStack) (P Q : Tet) :
    Fits P Q ↔ Accept P Q
      (chartBases alg (canonical P) (canonical Q))
      (chartBases alg (canonical P) (mirror (canonical Q))) :=
  edge_length_test cad _ _ _ _

#print axioms TetraGeom.proper_accept
#print axioms TetraGeom.chart_root_degrees
#print axioms TetraGeom.edge_length_test_exists
end TetraGeom
