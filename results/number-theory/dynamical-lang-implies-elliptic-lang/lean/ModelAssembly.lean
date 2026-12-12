import Moduli
import Telescope
import NorthcottFinish

namespace DynamicalLang

open Height
variable {K L : Type*} [Field K] [Field L] [AdmissibleAbsValues K] [AdmissibleAbsValues L]

/-- Short Weierstrass normal forms under a change of scale. The standard
classification is used only to supply this exhaustive case split. -/
def TwistCoordinates (f : K →+* L) (A B a b : K) (X Y : L) : Prop :=
  (∃ (d y : K) (u : L), d ≠ 0 ∧ y ≠ 0 ∧ A = a*d^2 ∧ B = b*d^3 ∧
       u^2 = f d ∧ Y = f y/u^3) ∨
  (∃ (y : K) (u : L), A ≠ 0 ∧ B = 0 ∧ y ≠ 0 ∧ u^4 = f A ∧ Y = f y/u^3) ∨
  (∃ (x y : K) (u : L), A = 0 ∧ B ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧
       u^6 = f B ∧ X = f x/u^2 ∧ Y = f y/u^3)

theorem bounded_twist_coefficients (f : K →+* L) (A B a b : K) (X Y : L)
    (cK cL M : ℝ) (hcK : 0 ≤ cK) (hcL : 0 ≤ cL) (hM : 0 ≤ M)
    (compat : ∀ r : K, hOf cL (f r) = hOf cK r)
    (hc : TwistCoordinates f A B a b X Y)
    (hX : hOf cL X ≤ M) (hY : hOf cL Y ≤ M)
    (href : hOf cK a ≤ M ∧ hOf cK b ≤ M) :
    ∃ v : K, v ≠ 0 ∧ hOf cK (scaled A B v).1 ≤ 12*M ∧
                       hOf cK (scaled A B v).2 ≤ 12*M := by
  rcases hc with ⟨d,y,u,hd,hy,hA,hB,hu,hYu⟩ |
    ⟨y,u,hA,hB,hy,hu,hYu⟩ | ⟨x,y,u,hA,hB,hx,hy,hu,hXu,hYu⟩
  · obtain ⟨r,v,hv,he,h1,h2⟩ :=
      quadratic_model_height a b d y f u Y hd hy hu hYu cK cL hcK compat
    refine ⟨v,hv,?_,?_⟩ <;> rw [hA,hB,he]
    · linarith only [h1,hY,href.1,hM]
    · linarith only [h2,hY,href.2,hM]
  · obtain ⟨r,v,hv,he,h⟩ := quartic_model_height A y f u Y hA hy hu hYu cK cL compat
    refine ⟨v,hv,?_,?_⟩ <;> rw [hB,he]
    · linarith only [h,hM,hY]
    · simp [hOf]
      linarith
  · obtain ⟨r,v,hv,he,h⟩ := sextic_model_height B x y f u X Y hB hx hy hu hXu hYu cK cL hcL compat
    refine ⟨v,hv,?_,?_⟩ <;> rw [hA,he]
    · simp [hOf]
      linarith
    · linarith only [h,hX,hY]

#print axioms bounded_twist_coefficients
end DynamicalLang
