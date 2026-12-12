import Twists
import Mathlib.NumberTheory.Height.Basic
import Mathlib.Tactic.Linarith

namespace DynamicalLang
open Height
variable {K L : Type*} [Field K] [Field L] [AdmissibleAbsValues K] [AdmissibleAbsValues L]

noncomputable def hOf {F : Type*} [Field F] [AdmissibleAbsValues F] (c : ℝ) (x : F) : ℝ :=
  c * logHeight₁ x

theorem hOf_mul_le {F : Type*} [Field F] [AdmissibleAbsValues F] {c : ℝ}
    (hc : 0 ≤ c) (x y : F) : hOf c (x*y) ≤ hOf c x + hOf c y := by
  simpa only [hOf, mul_add] using mul_le_mul_of_nonneg_left (logHeight₁_mul_le x y) hc

theorem hOf_pow {F : Type*} [Field F] [AdmissibleAbsValues F] (c : ℝ)
    (x : F) (n : ℕ) : hOf c (x^n) = n * hOf c x := by rw [hOf,hOf,logHeight₁_pow]; ring

theorem quadratic_model_height (a b d y : K) (f : K →+* L)
    (u Y : L) (hd : d ≠ 0) (hy : y ≠ 0) (hu : u^2 = f d) (hY : Y = f y/u^3)
    (cK cL : ℝ) (hcK : 0 ≤ cK)
    (compat : ∀ r : K, hOf cL (f r) = hOf cK r) :
    ∃ (r v : K), v ≠ 0 ∧ scaled (a*d^2) (b*d^3) v = (a*r^2,b*r^3) ∧
       hOf cK (a*r^2) ≤ hOf cK a + 4*hOf cL Y ∧
       hOf cK (b*r^3) ≤ hOf cK b + 6*hOf cL Y := by
  obtain ⟨r,v,hv,hr,ht⟩ := quadratic_twist_rep d y f u Y hd hy hu hY
  have he := compat r
  rw [hr,hOf_pow] at he
  norm_num at he
  refine ⟨r,v,hv,quadratic_change ht,?_,?_⟩
  · have h := hOf_mul_le hcK a (r^2)
    rw [hOf_pow] at h
    norm_num at h
    linarith
  · have h := hOf_mul_le hcK b (r^3)
    rw [hOf_pow] at h
    norm_num at h
    linarith

theorem quartic_model_height (a y : K) (f : K →+* L)
    (u Y : L) (ha : a ≠ 0) (hy : y ≠ 0) (hu : u^4 = f a) (hY : Y = f y/u^3)
    (cK cL : ℝ)
    (compat : ∀ r : K, hOf cL (f r) = hOf cK r) :
    ∃ (r v : K), v ≠ 0 ∧ scaled a 0 v = (r,0) ∧ hOf cK r = 4*hOf cL Y := by
  obtain ⟨r,v,hv,hr,ht⟩ := quartic_twist_rep a y f u Y ha hy hu hY
  refine ⟨r,v,hv,by simp [scaled,ht],?_⟩
  rw [← compat r,hr,hOf_pow]
  norm_num

theorem sextic_model_height (b x y : K) (f : K →+* L)
    (u X Y : L) (hb : b ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hu : u^6 = f b)
    (hX : X = f x/u^2) (hY : Y = f y/u^3)
    (cK cL : ℝ) (hcL : 0 ≤ cL)
    (compat : ∀ r : K, hOf cL (f r) = hOf cK r) :
    ∃ (r v : K), v ≠ 0 ∧ scaled 0 b v = (0,r) ∧
       hOf cK r ≤ 6*(hOf cL X + hOf cL Y) := by
  obtain ⟨r,v,hv,hr,ht⟩ := sextic_twist_rep b x y f u X Y hb hx hy hu hX hY
  refine ⟨r,v,hv,by simp [scaled,ht],?_⟩
  rw [← compat r,hr]
  have h := hOf_mul_le hcL ((X^3)^2) ((Y^2)^3)
  simp only [hOf_pow, Nat.cast_ofNat] at h
  linarith

#print axioms quadratic_model_height
#print axioms quartic_model_height
#print axioms sextic_model_height
end DynamicalLang
