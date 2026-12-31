import Space
import PlanePolygon
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv
open scoped BigOperators Real InnerProductSpace
open Set Function
namespace Bacher
noncomputable section
abbrev Coord (m : ℕ) := Fin 2⊕Fin m

def coordinates {m : ℕ} (x : Space m) : Coord m→ℝ :=
  Sum.elim (fun i=>if i=0 then (planePart x).re else (planePart x).im) (cubePart x)

theorem coordinates_surjective (m : ℕ) : Surjective (coordinates (m:=m)) := by
  intro f
  refine ⟨WithLp.toLp 2 (⟨f (Sum.inl 0),f (Sum.inl 1)⟩,WithLp.toLp 2 (fun i=>f (Sum.inr i))),?_⟩
  funext i
  cases i with
  | inl i=>fin_cases i <;> simp [coordinates,planePart]
  | inr i=>rfl

theorem coordinates_inner {m : ℕ} (x y : Space m) :
    ∑i : Coord m,coordinates x i*coordinates y i=⟪x,y⟫_ℝ := by
  rw [Fintype.sum_sum_type,WithLp.prod_inner_apply,inner_complex_coords,PiLp.inner_apply]
  simp [coordinates,Fin.sum_univ_two,planePart,cubePart]
  congr 1
  funext i
  exact mul_comm _ _

theorem coordinates_injective (m : ℕ) : Injective (coordinates (m:=m)) := by
  intro x y he
  apply WithLp.ofLp_injective
  apply Prod.ext
  · apply Complex.ext
    · exact congrFun he (Sum.inl 0)
    · exact congrFun he (Sum.inl 1)
  · apply WithLp.ofLp_injective
    funext i
    exact congrFun he (Sum.inr i)

/-- The actual algebraic Laplacian in an orthonormal coordinate basis. -/
def laplacePoly {m : ℕ} (p : MvPolynomial (Coord m) ℝ) : MvPolynomial (Coord m) ℝ :=
  ∑i,MvPolynomial.pderiv i (MvPolynomial.pderiv i p)

def HarmonicPolynomial {m : ℕ} (l : ℕ) (p : MvPolynomial (Coord m) ℝ) : Prop :=
  p.IsHomogeneous l ∧ laplacePoly p=0
end
end Bacher
