import Roots
import ZeroGap
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic

namespace SB
/-- Existence of the roots of a real-coefficient quadratic, using just the
    real square root of the absolute discriminant. -/
theorem quadratic_roots (P Q:ℤ) (hQ:Q≠0) (hd:P^2≠4*Q) :
    ∃ a b:ℂ, a+b=(P:ℂ) ∧ a*b=(Q:ℂ) ∧ a≠0 ∧ b≠0 ∧ a≠b := by
  let D:ℝ:=(P:ℝ)^2-4*(Q:ℝ)
  have hD : D≠0 := by
    intro h
    dsimp [D] at h
    have H:(P:ℝ)^2=4*(Q:ℝ):=sub_eq_zero.mp h
    exact hd (by exact_mod_cast H)
  have he:∃ s:ℂ, s^2=(D:ℂ):=by
    by_cases h:0≤D
    · refine ⟨(Real.sqrt D:ℂ),?_⟩
      exact_mod_cast Real.sq_sqrt h
    · have h':0≤ -D:=by linarith
      refine ⟨Complex.I*(Real.sqrt (-D):ℂ),?_⟩
      rw [mul_pow,Complex.I_sq,←Complex.ofReal_pow,Real.sq_sqrt h']
      push_cast
      ring
  obtain ⟨s,hs⟩:=he
  have hs0:s≠0:=by
    intro h
    rw [h,zero_pow (by decide : (2:ℕ)≠0)] at hs
    exact hD (by exact_mod_cast hs.symm)
  have hs':s^2=(P:ℂ)^2-4*(Q:ℂ):=by
    rw [hs]
    dsimp [D]
    push_cast
    rfl
  let a:ℂ:=((P:ℂ)+s)/2
  let b:ℂ:=((P:ℂ)-s)/2
  have hS:a+b=(P:ℂ):=by dsimp [a,b]; ring
  have hP:a*b=(Q:ℂ):=by
    dsimp [a,b]
    linear_combination -(1/4:ℂ)*hs'
  have hq:(Q:ℂ)≠0:=by exact_mod_cast hQ
  have hab:a*b≠0:=hP ▸ hq
  refine ⟨a,b,hS,hP,fun h=>hab (by rw [h,zero_mul]),
    fun h=>hab (by rw [h,mul_zero]),?_⟩
  intro H
  apply hs0
  dsimp [a,b] at H
  linear_combination H

/-- Binet representation; the Hankel determinant identity certifies that
    both coefficients are nonzero. -/
theorem binet_representation {P Q:ℤ} {F:Seq} (R:Rec P Q F) (hH:Hankel F≠0)
    {a b:ℂ} (hS:a+b=(P:ℂ)) (hP:a*b=(Q:ℂ)) (hab:a≠b) :
    ∃ u v:ℂ,u≠0 ∧ v≠0 ∧ ∀ n:ℕ,(F n:ℂ)=u*a^n+v*b^n := by
  let u:ℂ:=((F 1:ℂ)-b*(F 0:ℂ))/(a-b)
  let v:ℂ:=(a*(F 0:ℂ)-(F 1:ℂ))/(a-b)
  have hd:a-b≠0:=sub_ne_zero.mpr hab
  have h0:(F 0:ℂ)=u+v:=by dsimp [u,v]; field_simp; ring
  have h1:(F 1:ℂ)=u*a+v*b:=by dsimp [u,v]; field_simp; ring
  have ra:=root_equation hS hP
  have rs:b+a=(P:ℂ):=(add_comm _ _).trans hS
  have rp:b*a=(Q:ℂ):=(mul_comm _ _).trans hP
  have rb:=root_equation rs rp
  have rF:RecR (P:ℂ) (Q:ℂ) (fun n=>(F n:ℂ)):=by
    intro n
    dsimp
    rw [R n]
    push_cast
    rfl
  have rg:RecR (P:ℂ) (Q:ℂ) (fun n=>u*a^n+v*b^n):=by
    intro n
    dsimp
    rw [pow_add,pow_add,ra,rb,pow_succ,pow_succ]
    ring
  have E:∀ n:ℕ,(F n:ℂ)=u*a^n+v*b^n := by
    intro n
    exact congrFun (rec_unique_forward rF rg (by simpa using h0) (by simpa using h1)) n
  have HH:(Hankel F:ℂ)=u*v*(a-b)^2:=by
    unfold Hankel
    push_cast
    rw [E 0,E 1,E 2]
    ring
  have hn:(Hankel F:ℂ)≠0:=by exact_mod_cast hH
  refine ⟨u,v,?_,?_,E⟩
  · intro h
    apply hn
    rw [HH,h,zero_mul,zero_mul]
  · intro h
    apply hn
    rw [HH,h,mul_zero,zero_mul]

end SB
