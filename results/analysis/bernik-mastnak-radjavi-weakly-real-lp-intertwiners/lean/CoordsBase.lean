import Base
import Mathlib.Tactic.Abel
namespace BMR
noncomputable section
structure RealCoords (X V : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedSpace ℂ X] [NormedAddCommGroup V] [NormedSpace ℝ V] where
  coords : X ≃L[ℝ] (V×V)
  imul : ∀ x, coords (Complex.I • x) = (-(coords x).2,(coords x).1)

variable {E V X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]

def split (J : E →L[ℝ] V) (P : V →L[ℝ] E) (h : Function.LeftInverse P J) :
    V ≃L[ℝ] (E × P.ker) := by
  let Q : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - J.comp P
  have hQ (v : V) : Q v ∈ P.ker := by
    change P (v-J (P v))=0
    rw [map_sub,h,sub_self]
  let A := P.prod (Q.codRestrict P.ker hQ)
  let B := J.coprod P.ker.subtypeL
  refine ContinuousLinearEquiv.equivOfInverse A B ?_ ?_
  · intro v
    change J (P v)+(v-J (P v))=v
    abel
  · rintro ⟨e,f⟩
    have Hf : P f=0 := f.property
    apply Prod.ext
    · change P (J e+f)=e
      rw [map_add,h e,Hf,add_zero]
    · apply Subtype.ext
      change J e+f-J (P (J e+f))=f
      rw [map_add,h e,Hf,add_zero]
      abel

def splitCoords (C : RealCoords X V) (J : E →L[ℝ] V) (P : V →L[ℝ] E)
    (h : Function.LeftInverse P J) : X ≃L[ℝ] ((E × P.ker) × (E × P.ker)) :=
  C.coords.trans ((split J P h).prodCongr (split J P h))

lemma splitCoords_imul (C : RealCoords X V) (J : E →L[ℝ] V) (P : V →L[ℝ] E)
    (h : Function.LeftInverse P J) (x : X) :
    splitCoords C J P h (Complex.I • x) =
    (-(splitCoords C J P h x).2,(splitCoords C J P h x).1) := by
  simp only [splitCoords,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.prodCongr_apply,C.imul,map_neg]
end
end BMR
