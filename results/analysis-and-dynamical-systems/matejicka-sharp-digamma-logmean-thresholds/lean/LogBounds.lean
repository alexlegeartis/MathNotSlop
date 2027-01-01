import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Real Set
namespace RatioBounds
private lemma increasing {f d : ℝ → ℝ} (hf : ∀ x : ℝ, 0<x → HasDerivAt f (d x) x)
    (hd : ∀ x : ℝ, 1<x → 0<d x) (h1 : f 1 = 0) {x : ℝ} (hx : 1<x) : 0 < f x := by
  have hm : StrictMonoOn f (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · intro y hy
      exact (hf y (lt_of_lt_of_le zero_lt_one hy)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      intro y hy
      rw [(hf y (zero_lt_one.trans hy)).deriv]
      exact hd y hy
  simpa only [h1] using hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx

theorem lower_log {r : ℝ} (hr : 1<r) :
    log r < (r+1)*(r^3-1)/(3*(r+r^3)) := by
  let f := fun x : ℝ => (x+1)*(x^3-1)/(3*(x+x^3)) - log x
  let d := fun x : ℝ => (x-1)^4*(x^2+x+1)/(3*x^2*(x^2+1)^2)
  have hf : ∀ x : ℝ, 0<x → HasDerivAt f (d x) x := by
    intro x hx
    have H := hasDerivAt_id' x
    have D := (((H.add_const 1).mul ((H.pow 3).sub_const 1)).div
      ((H.add (H.pow 3)).const_mul 3) (by change 3*(x+x^3) ≠ 0; positivity)).sub (Real.hasDerivAt_log hx.ne')
    unfold f d
    convert D using 1 <;> try dsimp
    all_goals try rfl
    all_goals rw [show x+x^3=x*(x^2+1) by ring]
    all_goals field_simp [hx.ne',show x^2+1 ≠ 0 by positivity] <;> ring
  exact sub_pos.mp (increasing hf (by
    intro x hx
    have hp := sub_pos.mpr hx
    have hx0 := zero_lt_one.trans hx
    unfold d
    positivity) (by norm_num [f]) hr)

theorem upper_log {r : ℝ} (hr : 1<r) :
    (r^2-1)*(2*r+1)/(r*(r^2+2*r+3)) < log r := by
  let f := fun x : ℝ => log x - (x^2-1)*(2*x+1)/(x*(x^2+2*x+3))
  let d := fun x : ℝ => (x-1)^3*(x+1)*(x+3)/(x*(x^2+2*x+3))^2
  have hf : ∀ x : ℝ, 0<x → HasDerivAt f (d x) x := by
    intro x hx
    have H := hasDerivAt_id' x
    have D := (Real.hasDerivAt_log hx.ne').sub
      ((((H.pow 2).sub_const 1).mul ((H.const_mul 2).add_const 1)).div
        (H.mul (((H.pow 2).add (H.const_mul 2)).add_const 3)) (by change x*(x^2+2*x+3) ≠ 0; positivity))
    unfold f d
    convert D using 1 <;> try dsimp
    all_goals try rfl
    all_goals simp only [pow_one,one_mul,mul_one]
    all_goals field_simp [hx.ne',show x^2+2*x+3 ≠ 0 by positivity] <;> ring
  exact sub_pos.mp (increasing hf (by
    intro x hx
    have hp := sub_pos.mpr hx
    have hx0 := zero_lt_one.trans hx
    unfold d
    positivity) (by norm_num [f]) hr)
end RatioBounds
