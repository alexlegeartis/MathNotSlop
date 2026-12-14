import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace OSP.Erdos827
abbrev Point := ℝ × ℝ

noncomputable def squareDist (a b : Point) : ℝ :=
  (a.1-b.1)^2 + (a.2-b.2)^2

theorem two_centers (a b c d e : Point) (r : ℝ)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hc1 : squareDist c a = r) (hc2 : squareDist c b = r)
    (hd1 : squareDist d a = r) (hd2 : squareDist d b = r)
    (he1 : squareDist e a = r) (he2 : squareDist e b = r) :
    e = c ∨ e = d := by
  let A := a.1-b.1
  let B := a.2-b.2
  let u := d.1-c.1
  let v := d.2-c.2
  let w := e.1-c.1
  let z := e.2-c.2
  have hdu : A*u+B*v=0 := by
    dsimp [A,B,u,v]
    unfold squareDist at *
    linarith only [show 2*((a.1-b.1)*(d.1-c.1)+(a.2-b.2)*(d.2-c.2)) =
      ((d.1-b.1)^2+(d.2-b.2)^2)-((d.1-a.1)^2+(d.2-a.2)^2) -
      (((c.1-b.1)^2+(c.2-b.2)^2)-((c.1-a.1)^2+(c.2-a.2)^2)) by ring,
      hc1,hc2,hd1,hd2]
  have hew : A*w+B*z=0 := by
    dsimp [A,B,w,z]
    unfold squareDist at *
    linarith only [show 2*((a.1-b.1)*(e.1-c.1)+(a.2-b.2)*(e.2-c.2)) =
      ((e.1-b.1)^2+(e.2-b.2)^2)-((e.1-a.1)^2+(e.2-a.2)^2) -
      (((c.1-b.1)^2+(c.2-b.2)^2)-((c.1-a.1)^2+(c.2-a.2)^2)) by ring,
      hc1,hc2,he1,he2]
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! H
    exact hab (Prod.ext (sub_eq_zero.mp H.1) (sub_eq_zero.mp H.2))
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! H
    exact hcd (Prod.ext (sub_eq_zero.mp H.1).symm (sub_eq_zero.mp H.2).symm)
  have hdet : u*z-v*w=0 := by
    rcases hAB with hA|hB
    · apply (mul_eq_zero.mp (_ : A*(u*z-v*w)=0)).resolve_left hA
      linear_combination z*hdu-v*hew
    · apply (mul_eq_zero.mp (_ : B*(u*z-v*w)=0)).resolve_left hB
      linear_combination u*hew-w*hdu
  obtain ⟨t,htw,htz⟩ : ∃ t : ℝ, w=t*u ∧ z=t*v := by
    rcases huv with hU|hV
    · refine ⟨w/u,(div_mul_cancel₀ w hU).symm,?_⟩
      rw [div_mul_eq_mul_div, eq_div_iff hU]
      linarith only [hdet,show z*u=u*z by ring,show w*v=v*w by ring]
    · refine ⟨z/v,?_,(div_mul_cancel₀ z hV).symm⟩
      rw [div_mul_eq_mul_div, eq_div_iff hV]
      linarith only [hdet,show w*v=v*w by ring,show z*u=u*z by ring]
  have hpx : e.1=c.1+t*u := by change e.1-c.1=t*u at htw; linarith
  have hpy : e.2=c.2+t*v := by change e.2-c.2=t*v at htz; linarith
  have hdx : d.1=c.1+u := by dsimp [u]; ring
  have hdy : d.2=c.2+v := by dsimp [v]; ring
  have hd' : u^2+v^2+2*((c.1-a.1)*u+(c.2-a.2)*v)=0 := by
    unfold squareDist at hd1 hc1
    rw [hdx,hdy] at hd1
    linear_combination hd1-hc1
  have he' : t^2*(u^2+v^2)+2*t*((c.1-a.1)*u+(c.2-a.2)*v)=0 := by
    unfold squareDist at he1 hc1
    rw [hpx,hpy] at he1
    linear_combination he1-hc1
  have hfac : (t*(t-1))*(u^2+v^2)=0 := by linear_combination he'-t*hd'
  have hvpos : u^2+v^2 ≠ 0 := by
    rcases huv with hu|hv
    · have hp : 0<u^2 := sq_pos_of_ne_zero hu
      nlinarith only [hp,sq_nonneg v]
    · have hp : 0<v^2 := sq_pos_of_ne_zero hv
      nlinarith only [hp,sq_nonneg u]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hvpos) with ht|ht
  · left
    simp [ht] at hpx hpy
    exact Prod.ext hpx hpy
  · right
    have ht' := sub_eq_zero.mp ht
    rw [ht',one_mul] at hpx hpy
    exact Prod.ext (hpx.trans hdx.symm) (hpy.trans hdy.symm)

#print axioms two_centers
end OSP.Erdos827
