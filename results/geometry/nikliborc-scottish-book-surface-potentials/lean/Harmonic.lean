import Base
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
noncomputable section
namespace NP
def H (x : V) : ℝ := x 2 ^ 3 - 3 * x 2 * (x 0 ^ 2 + x 1 ^ 2) / 2 - x 2
def DH (x : V) (i : Fin 3) (s : ℝ) : ℝ :=
  3*(x 2+s*e i 2)^2*e i 2 -
  (3*e i 2*((x 0+s*e i 0)^2+(x 1+s*e i 1)^2) +
   3*(x 2+s*e i 2)*(2*(x 0+s*e i 0)*e i 0+2*(x 1+s*e i 1)*e i 1))/2 - e i 2
lemma dH (x : V) (i : Fin 3) (s : ℝ) :
    deriv (fun t : ℝ => H (x+t • e i)) s = DH x i s := by
  have h (j : Fin 3) : HasDerivAt (fun t : ℝ => x j + t * e i j) (e i j) s := by
    simpa using ((hasDerivAt_id' s).mul_const (e i j)).const_add (x j)
  convert (((((h 2).pow 3).sub ((((h 2).const_mul 3).mul
    (((h 0).pow 2).add ((h 1).pow 2))).div_const 2)).sub (h 2))).deriv using 1
  all_goals first | rfl | (unfold DH; norm_num <;> ring)
lemma lap_H (x : V) : Lap H x = 0 := by
  unfold Lap
  simp_rw [dH]
  have h (i : Fin 3) : deriv (DH x i) 0 =
      6*x 2*(e i 2)^2 - 6*e i 2*(x 0*e i 0+x 1*e i 1) -
      3*x 2*((e i 0)^2+(e i 1)^2) := by
    have g (j : Fin 3) : HasDerivAt (fun t : ℝ => x j + t * e i j) (e i j) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (e i j)).const_add (x j)
    have q := ((g 0).pow 2).add ((g 1).pow 2)
    have r := (((g 0).const_mul 2).mul_const (e i 0)).add
      (((g 1).const_mul 2).mul_const (e i 1))
    have dh := (((((g 2).pow 2).const_mul 3).mul_const (e i 2)).sub
      (((q.const_mul (3*e i 2)).add (((g 2).const_mul 3).mul r)).div_const 2)).sub_const (e i 2)
    convert dh.deriv using 1
    all_goals first | rfl | (norm_num <;> ring)
  rw [Fin.sum_univ_three, h, h, h]
  norm_num [e, PiLp.single_apply, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide] <;> ring
lemma grad_poles (x : V) (h : DifferentiableAt ℝ H x) (hx : x = north ∨ x = south) :
    grad H x = xyz 0 0 2 := by
  have g (i : Fin 3) : grad H x i = DH x i 0 := by
    change fderiv ℝ H x (e i) = _
    rw [← h.lineDeriv_eq_fderiv, lineDeriv, dH]
  apply ext3 <;> rw [g] <;> rcases hx with rfl | rfl <;>
    norm_num [DH, e, north, south, PiLp.single_apply, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
end NP
