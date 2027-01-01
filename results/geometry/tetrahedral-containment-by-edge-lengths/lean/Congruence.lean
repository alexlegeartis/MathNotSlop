module
public import Lengths
public import Reflection
@[expose] public section
open scoped Matrix BigOperators
open Matrix Finset
namespace TetraGeom

theorem ortho_transpose {R : M} (hR : Ortho R) : Ortho Rᵀ := by
  unfold Ortho
  rw [Matrix.transpose_transpose]
  exact ortho_right hR

theorem congruent_gram {P Q : Tet} (hG : P.Bᵀ*P.B=Q.Bᵀ*Q.B) :
    ∃ R : M,Ortho R ∧ R*P.B=Q.B := by
  let R := Q.B*P.L
  refine ⟨R,?_,?_⟩
  · unfold Ortho R
    calc
      _=P.Lᵀ*(Q.Bᵀ*Q.B)*P.L := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _=P.Lᵀ*(P.Bᵀ*P.B)*P.L := by rw [hG]
      _=(P.B*P.L)ᵀ*(P.B*P.L) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _=1 := by rw [P.BL,Matrix.transpose_one,Matrix.one_mul]
  · change Q.B*P.L*P.B=Q.B
    rw [Matrix.mul_assoc,P.LB,Matrix.mul_one]

theorem same_edges_congruent {P Q : Tet} (h : edgeSq P=edgeSq Q) :
    ∃ R : M,Ortho R ∧ R*P.B=Q.B := by
  apply congruent_gram
  rw [←gramOf_exact P,←gramOf_exact Q,h]

theorem hull_transport {P Q : Tet} {R : M} (h : R*P.B=Q.B) (z : V) :
    z∈Q.hull ↔ ∃ x∈P.hull,R *ᵥ x=z := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨P.B *ᵥ y,⟨y,hy,rfl⟩,by rw [Matrix.mulVec_mulVec,h]⟩
  · rintro ⟨x,⟨y,hy,rfl⟩,hz⟩
    exact ⟨y,hy,by rw [←h,←Matrix.mulVec_mulVec,hz]⟩

def Fits (P Q : Tet) : Prop := ∃ R : M,Ortho R ∧ ∃ t,setFit P Q R t

theorem fit_reorient {P P' Q Q' : Tet} {U V0 : M}
    (hu : Ortho U) (hv : Ortho V0) (hP : U*P.B=P'.B) (hQ : V0*Q.B=Q'.B) :
    Fits P Q → Fits P' Q' := by
  rintro ⟨R,hR,t,ht⟩
  let R' := U*R*V0ᵀ
  refine ⟨R',ortho_mul (ortho_mul hu hR) (ortho_transpose hv),U *ᵥ t,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (hull_transport hQ z).mp hz
  have hh := ht x hx
  apply (hull_transport hP _).mpr
  refine ⟨R *ᵥ x+t,hh,?_⟩
  unfold R'
  rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  have hV : U*R*V0ᵀ*V0=U*R := by rw [Matrix.mul_assoc,hv,Matrix.mul_one]
  rw [hV]

theorem fit_congruence_iff {P P' Q Q' : Tet} {U V0 : M}
    (hu : Ortho U) (hv : Ortho V0) (hP : U*P.B=P'.B) (hQ : V0*Q.B=Q'.B) :
    Fits P Q ↔ Fits P' Q' := by
  refine ⟨fit_reorient hu hv hP hQ,?_⟩
  apply fit_reorient (ortho_transpose hu) (ortho_transpose hv)
  · rw [←hP,←Matrix.mul_assoc,hu,Matrix.one_mul]
  · rw [←hQ,←Matrix.mul_assoc,hv,Matrix.one_mul]

theorem canonical_fits (P Q : Tet) : Fits P Q ↔ Fits (canonical P) (canonical Q) := by
  obtain ⟨U,hu,hP⟩ := congruent_gram (canonical_gram P).symm
  obtain ⟨V0,hv,hQ⟩ := congruent_gram (canonical_gram Q).symm
  exact fit_congruence_iff hu hv hP hQ

theorem lengths_decide_fit {P P' Q Q' : Tet} (hP : edgeSq P=edgeSq P') (hQ : edgeSq Q=edgeSq Q') :
    Fits P Q ↔ Fits P' Q' := by
  rw [canonical_fits P Q,canonical_fits P' Q']
  obtain ⟨U,hu,heU⟩ := same_edges_congruent hP
  obtain ⟨V0,hv,heV⟩ := same_edges_congruent hQ
  rw [←canonical_fits P Q,←canonical_fits P' Q']
  exact fit_congruence_iff hu hv heU heV

#print axioms TetraGeom.same_edges_congruent
#print axioms TetraGeom.canonical_fits
end TetraGeom
