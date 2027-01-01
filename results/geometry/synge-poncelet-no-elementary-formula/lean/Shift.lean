import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring
open Polynomial
namespace Synge
variable {K : Type*} [Field K]
theorem shift_obstruction (p q : K[X]) (a c : K)
    (ha : a ≠ 0) (hinj : Function.Injective (fun n : ℕ => a^n))
    (hc : c ≠ 0) (hq : q ≠ 0) :
    p * q.comp (C a * X) - p.comp (C a * X) * q ≠
      C c * (q * q.comp (C a * X)) := by
  intro h
  let T := C a * X
  have ht : T.natDegree = 1 := natDegree_C_mul_X a ha
  have hd (f : K[X]) : (f.comp T).natDegree = f.natDegree := by rw [natDegree_comp, ht, mul_one]
  have hl (f : K[X]) : (f.comp T).leadingCoeff = f.leadingCoeff * a^f.natDegree := by
    rw [leadingCoeff_comp (by rw [ht]; decide),show T.leadingCoeff = a from leadingCoeff_C_mul_X a]
  have top (f g : K[X]) :
      (f * g.comp T).coeff (f.natDegree+g.natDegree) =
      f.leadingCoeff * (g.leadingCoeff * a^g.natDegree) := by
    simpa only [hd,hl] using coeff_mul_degree_add_degree f (g.comp T)
  have rev (f g : K[X]) :
      (f.comp T * g).coeff (f.natDegree+g.natDegree) =
      f.leadingCoeff * a^f.natDegree * g.leadingCoeff := by
    simpa only [hd,hl] using coeff_mul_degree_add_degree (f.comp T) g
  have hn : c * (q.leadingCoeff * (q.leadingCoeff * a^q.natDegree)) ≠ 0 := by
    have H := leadingCoeff_ne_zero.mpr hq
    exact mul_ne_zero hc (mul_ne_zero H (mul_ne_zero H (pow_ne_zero _ ha)))
  have eqn (n : ℕ) : (p * q.comp T).coeff n - (p.comp T * q).coeff n =
      c * (q * q.comp T).coeff n := by
    simpa only [coeff_sub,coeff_C_mul] using congrArg (fun f : K[X] => f.coeff n) h
  rcases lt_trichotomy p.natDegree q.natDegree with lt|eq|gt
  · have H := eqn (q.natDegree+q.natDegree)
    rw [top,coeff_eq_zero_of_natDegree_lt (show (p*q.comp T).natDegree < q.natDegree+q.natDegree by exact lt_of_le_of_lt (natDegree_mul_le) (by rw [hd]; omega)),
      coeff_eq_zero_of_natDegree_lt (show (p.comp T*q).natDegree < q.natDegree+q.natDegree by exact lt_of_le_of_lt natDegree_mul_le (by rw [hd]; omega))] at H
    exact hn (H.symm.trans (sub_zero _))
  · have H := eqn (p.natDegree+q.natDegree)
    rw [top,rev,eq,top] at H
    exact hn (H.symm.trans (by ring))
  · have H := eqn (p.natDegree+q.natDegree)
    rw [top,rev,coeff_eq_zero_of_natDegree_lt (show (q*q.comp T).natDegree < p.natDegree+q.natDegree by exact lt_of_le_of_lt natDegree_mul_le (by rw [hd]; omega)),mul_zero] at H
    have hp : p ≠ 0 := by intro e; simp [e] at gt
    have H' : (p.leadingCoeff*q.leadingCoeff)*(a^q.natDegree - a^p.natDegree) = 0 := by
      rw [← H]
      ring
    exact gt.ne (hinj (sub_eq_zero.mp ((mul_eq_zero.mp H').resolve_left
      (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq)))))
end Synge
