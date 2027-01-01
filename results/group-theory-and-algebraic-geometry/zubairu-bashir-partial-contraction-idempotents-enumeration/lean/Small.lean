import FullSeries
import Resolvent
import Relabel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
namespace ZB
open PowerSeries
variable {R : Type*} [CommRing R]

lemma solveSmall (H A : PowerSeries R) (h : H = oneSeries + A * oneSeries * H) :
    H * (1-X-A) = 1 := by
  have g : (oneSeries : PowerSeries R) * (1-X) = 1 := geom_one
  linear_combination (1-X)*h + (1 + A*H)*g

lemma oneTail (z : Fin 1 → ℕ) (v : R) :
    tailSeries z 0 v * (1 - C (1+v) * X) = 1 := by
  have h := tail_transfer z 0 v
  rw [Fin.sum_univ_one,Nat.dist_self,kernel_geom,max_eq_left (by decide : 0 ≤ (1:ℕ)),pow_one] at h
  rw [map_add,map_one,add_mul,one_mul,sub_add_eq_sub_sub]
  apply solveSmall
  unfold oneSeries at *
  linear_combination h
lemma twoTail (z : Fin 2 → ℕ) (v : R) (d : ℕ) (hd : 0 < d)
    (hz : Nat.dist (z 0) (z 1) = d) :
    tailSeries z 0 v * (1 - C (1+v) * X - C v * X^d) = 1 := by
  have sym : tailSeries z 1 v = tailSeries z 0 v := by
    have iso : ∀ a b, Nat.dist (z a) (z b) =
        Nat.dist (z (Equiv.swap (0:Fin 2) 1 a)) (z (Equiv.swap (0:Fin 2) 1 b)) := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [Nat.dist_comm]
    apply PowerSeries.ext
    intro n
    simp only [tailSeries,coeff_mk]
    simpa using tail_relabel z z (Equiv.swap (0:Fin 2) 1) iso 1 n v
  have h := tail_transfer z 0 v
  rw [Fin.sum_univ_two,Nat.dist_self,hz,sym,kernel_geom,kernel_geom,
      max_eq_left (by decide : 0 ≤ (1:ℕ)),max_eq_right (show 1 ≤ d from hd),pow_one] at h
  rw [map_add,map_one,add_mul,one_mul,sub_add_eq_sub_sub,← sub_add_eq_sub_sub (1-X) (C v * X) (C v * X^d)]
  apply solveSmall
  unfold oneSeries at *
  linear_combination h
end ZB
