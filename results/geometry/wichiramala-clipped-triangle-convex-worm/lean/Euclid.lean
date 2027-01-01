import Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension
noncomputable section
open Set
namespace Wichiramala

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def toPlane (z:Pt):Plane := WithLp.toLp 2 ![z.1,z.2]
def fromPlane (z:Plane):Pt := (z 0,z 1)
@[simp] lemma from_to (z:Pt):fromPlane (toPlane z)=z:=by cases z; rfl
@[simp] lemma to_from (z:Plane):toPlane (fromPlane z)=z:=by
  ext i; fin_cases i <;> rfl

def planeLE:Pt≃ₗ[ℝ]Plane where
  toFun:=toPlane
  invFun:=fromPlane
  left_inv:=from_to
  right_inv:=to_from
  map_add' x y:=by ext i; fin_cases i <;> rfl
  map_smul' c x:=by ext i; fin_cases i <;> rfl

def planeCLE:Pt≃L[ℝ]Plane:=planeLE.toContinuousLinearEquiv

lemma continuous_toPlane : Continuous toPlane := planeCLE.continuous
lemma continuous_fromPlane : Continuous fromPlane := planeCLE.symm.continuous
lemma toPlane_inj : Function.Injective toPlane := planeLE.injective

lemma plane_dist_sq (x y:Plane):dist x y^2=sqdist (fromPlane x) (fromPlane y):=by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp [sqdist,fromPlane,Real.dist_eq,sq_abs]

lemma toPlane_dist_sq (x y:Pt):dist (toPlane x) (toPlane y)^2=sqdist x y:=by
  rw [plane_dist_sq,from_to,from_to]

-- Squared-distance model is the literal ordinary Euclidean metric,
-- not the max metric on the coordinate product.
lemma plane_isometry (f:Plane→Plane) (hf:Isometry f):EucIso (fun z=>fromPlane (f (toPlane z))):=by
  intro x y
  rw [←plane_dist_sq,hf.dist_eq,toPlane_dist_sq]

end Wichiramala
