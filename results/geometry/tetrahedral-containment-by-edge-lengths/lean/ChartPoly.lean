module
public import PolynomialBase
@[expose] public section
open scoped Matrix BigOperators
open Matrix Finset Polynomial
namespace TetraGeom

def Zcoef (b : Bool) : Fin 3→M :=
  ![!![chartSign b,0,0;0,chartSign b,0;0,0,1],
    !![0,-2*chartSign b,0;2*chartSign b,0,0;0,0,0],
    !![-chartSign b,0,0;0,-chartSign b,0;0,0,1]]
theorem Zcoef_eval (b : Bool) (x : ℝ) :
    (∑ a : Fin 3,x^a.val • Zcoef b a) = (1+x^2) • Zrot (chartC b x) (chartS b x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three,Zcoef,Zrot,chartC,chartS,ratC,ratS,Matrix.sum_apply] <;>
    field_simp [ne_of_gt (rat_denom_pos x)] <;> ring

def denomCoeff (a j : Fin 3) : ℝ := if a=1 ∨ j=1 then 0 else 1
theorem denom_eval (x y : ℝ) :
    (∑ j : Fin 3,(∑ a : Fin 3,denomCoeff a j*x^a.val)*y^j.val)=(1+x^2)*(1+y^2) := by
  simp [Fin.sum_univ_three,denomCoeff]
  ring

noncomputable def coefR (u e : V) (b d : Bool) (a j : Fin 3) : M :=
  frame u * Zcoef b a * Yrot 0 1 * Zcoef d j * (frame e)ᵀ

theorem coefR_eval (u e : V) (b d : Bool) (x y : ℝ) :
    (∑ j : Fin 3, y^j.val • (∑ a : Fin 3,x^a.val • coefR u e b d a j))=
      ((1+x^2)*(1+y^2)) • chartRot u e b d x y := by
  calc
    _ = frame u*(∑ a : Fin 3,x^a.val • Zcoef b a)*Yrot 0 1*
         (∑ j : Fin 3,y^j.val • Zcoef d j)*(frame e)ᵀ := by
      simp only [Finset.mul_sum,Finset.sum_mul,smul_mul_assoc,mul_smul_comm]
      rfl
    _ = _ := by
      rw [Zcoef_eval,Zcoef_eval]
      simp [chartRot,euler,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]

noncomputable def linear (P Q : Tet) (J : Fin 4→Fin 4) (R : M) : ℝ :=
  ∑ i,dot (P.normal i) (R *ᵥ Q.vertex (J i))

theorem linear_smul (P Q : Tet) (J : Fin 4→Fin 4) (a : ℝ) (R : M) :
    linear P Q J (a • R)=a*linear P Q J R := by
  simp [linear,Matrix.smul_mulVec,dot_smul,Finset.mul_sum]
theorem linear_sum {ι : Type*} [Fintype ι] (P Q : Tet) (J : Fin 4→Fin 4) (R : ι→M) :
    linear P Q J (∑ a,R a)=∑ a,linear P Q J (R a) := by
  simp_rw [linear,mat_sum_mulVec,dot_sum]
  exact Finset.sum_comm

noncomputable def chartPoly (P Q : Tet) (i j k : Fin 4) (b d : Bool)
    (J : Fin 4→Fin 4) : BP :=
  assemble (fun a l=>linear P Q J (coefR (P.normal i) (Q.vertex j-Q.vertex k) b d a l) -
    denomCoeff a l)

theorem chartPoly_deg (P Q : Tet) (i j k : Fin 4) (b d : Bool) (J : Fin 4→Fin 4) :
    BidegTwo (chartPoly P Q i j k b d J) := assemble_bideg _

theorem chartPoly_eval (P Q : Tet) (i j k : Fin 4) (b d : Bool) (J : Fin 4→Fin 4) (x y : ℝ) :
    evalXY (chartPoly P Q i j k b d J) x y =
      ((1+x^2)*(1+y^2))*(linear P Q J (chartRot (P.normal i) (Q.vertex j-Q.vertex k) b d x y)-1) := by
  unfold chartPoly
  rw [assemble_eval]
  simp_rw [sub_mul,Finset.sum_sub_distrib,sub_mul,Finset.sum_sub_distrib]
  rw [denom_eval]
  have h := congrArg (linear P Q J) (coefR_eval (P.normal i) (Q.vertex j-Q.vertex k) b d x y)
  simp_rw [linear_sum,linear_smul,linear_sum,linear_smul] at h
  have he : (∑ l : Fin 3,(∑ a : Fin 3,linear P Q J
      (coefR (P.normal i) (Q.vertex j-Q.vertex k) b d a l)*x^a.val)*y^l.val) =
      (1+x^2)*(1+y^2)*linear P Q J (chartRot (P.normal i) (Q.vertex j-Q.vertex k) b d x y) := by
    simpa only [mul_comm] using h
  rw [he]
  ring

theorem chartPoly_sign (P Q : Tet) (i j k : Fin 4) (b d : Bool) (x y : ℝ) :
    (∀ J,evalXY (chartPoly P Q i j k b d J) x y≤0) ↔
      energy P Q (chartRot (P.normal i) (Q.vertex j-Q.vertex k) b d x y)≤1 := by
  rw [energy_max_tuple]
  have hp : 0<(1+x^2)*(1+y^2) := mul_pos (rat_denom_pos x) (rat_denom_pos y)
  constructor <;> intro h J
  · have hh:=h J
    rw [chartPoly_eval] at hh
    have he := (nonpos_of_mul_nonpos_right hh hp)
    unfold linear at he
    linarith
  · rw [chartPoly_eval]
    apply mul_nonpos_of_nonneg_of_nonpos hp.le
    unfold linear
    linarith [h J]

#print axioms TetraGeom.chartPoly_deg
#print axioms TetraGeom.chartPoly_eval
#print axioms TetraGeom.chartPoly_sign
end TetraGeom
