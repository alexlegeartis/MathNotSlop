import Tail
open Real
namespace Strauch
noncomputable section
def prim2 (D : ℝ → ℝ) (y z : ℝ) :=
  (z^2/2 - (1+2*y)*z)*log z - z^2/4 + (1+2*y)*z +
  (1+y)^2*(log z*log (1+z) + D z)
lemma primitive2 (D : ℝ → ℝ) (y z : ℝ) (hz : 0 < z)
    (hd : HasDerivAt D (-log (1+z)/z) z) :
    HasDerivAt (prim2 D y) ((z-y)^2*log z/(1+z)) z := by
  have i := hasDerivAt_id' z
  have l := Real.hasDerivAt_log hz.ne'
  have r := (i.const_add 1).log (by linarith : 1+z ≠ 0)
  have a := ((((i.pow 2).div_const 2).sub (i.const_mul (1+2*y))).mul l)
  have b := (a.sub ((i.pow 2).div_const 4)).add (i.const_mul (1+2*y))
  have p := b.add (((l.mul r).add hd).const_mul ((1+y)^2))
  unfold prim2
  convert p using 1
  all_goals try rfl
  all_goals have hz' : 1+z ≠ 0 := by linarith
  all_goals simp only [Pi.sub_apply,Pi.pow_apply,Pi.add_apply,Pi.mul_apply, id_eq]
  all_goals field_simp <;> ring
lemma eval2 (D : ℝ → ℝ) (y : ℝ) (hd : D 1 = -π^2/12) :
    1+ (prim2 D y 1 - prim2 D y y) =
      7/4+y-7/4*y^2+(3/2*y^2+y)*log y -
        (1+y)^2*(π^2/12 + log y*log (1+y) + D y) := by
  unfold prim2
  rw [hd, Real.log_one]
  ring
end
end Strauch
