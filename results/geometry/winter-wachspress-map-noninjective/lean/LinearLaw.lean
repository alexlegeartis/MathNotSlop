import ActualFaces
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace WinterW

instance haarV2:Measure.IsAddHaarMeasure (volume : Measure V2):=Measure.prod.instIsAddHaarMeasure _ _
instance haarV3:Measure.IsAddHaarMeasure (volume : Measure V3):=Measure.prod.instIsAddHaarMeasure _ _

def lin3Map (u v w:V3):V3→ₗ[ℝ]V3 where
  toFun := lin3 u v w
  map_add' x y:=by
    rcases u with ⟨a,b,c⟩;rcases v with ⟨d,e,f⟩;rcases w with ⟨g,h,i⟩
    rcases x with ⟨x₁,x₂,x₃⟩;rcases y with ⟨y₁,y₂,y₃⟩
    ext <;> simp [lin3] <;> ring
  map_smul' t x:=lin3_smul u v w x t

def coord3 (v:V3)(i:Fin 3):ℝ:=
  match i.val with
  | 0=>v.1
  | 1=>v.2.1
  | _=>v.2.2
def equiv3 : V3≃ₗ[ℝ](Fin 3→ℝ) where
  toFun:=coord3
  invFun v:=(v 0,v 1,v 2)
  left_inv v:=by rcases v with ⟨x,y,z⟩;rfl
  right_inv v:=by funext i;fin_cases i <;> rfl
  map_add' x y:=by funext i;fin_cases i <;> rfl
  map_smul' r x:=by funext i;fin_cases i <;> rfl

def basis3:Module.Basis (Fin 3) ℝ V3:=Module.Basis.ofEquivFun equiv3

lemma basis0:basis3 0=(1,0,0):=by
  rw [basis3,Module.Basis.coe_ofEquivFun]
  rfl
lemma basis1:basis3 1=(0,1,0):=by
  rw [basis3,Module.Basis.coe_ofEquivFun]
  rfl
lemma basis2:basis3 2=(0,0,1):=by
  rw [basis3,Module.Basis.coe_ofEquivFun]
  rfl

lemma repr_coord (v:V3)(i:Fin 3):basis3.repr v i=coord3 v i:=
  Module.Basis.ofEquivFun_repr_apply equiv3 v i

lemma lin3Map_det (u v w:V3):LinearMap.det (lin3Map u v w)=det3 u v w:=by
  rw [←LinearMap.det_toMatrix basis3,Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply,repr_coord,basis0,basis1,basis2]
  rcases u with ⟨u1,u2,u3⟩
  rcases v with ⟨v1,v2,v3⟩
  rcases w with ⟨w1,w2,w3⟩
  simp [lin3Map,lin3,det3,coord3]
  ring

/-- Kernel proof of the actual determinant-volume premise using the
pinned Mathlib additive Haar linear-map image theorem. -/
theorem linearLaw_proved:LinearVolume3Law:=by
  intro u v w S _
  unfold vol3
  change (volume (lin3Map u v w '' S)).toReal=_
  rw [MeasureTheory.Measure.addHaar_image_linearMap,lin3Map_det,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

#print axioms linearLaw_proved
end WinterW
