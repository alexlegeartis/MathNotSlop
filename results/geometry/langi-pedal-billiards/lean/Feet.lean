import Triangle
import Derivative
namespace Langi.Data
variable (D : Data)
lemma distinct_feet {x y : V} (h : D.Good x y) :
    D.ha x y ≠ D.hb x y ∧ D.ha x y ≠ D.hc x y ∧ D.hb x y ≠ D.hc x y := by
  have hn : det y x ≠ 0 := by rw [det_swap]; exact neg_ne_zero.mpr h.1
  refine ⟨?_,?_,?_⟩
  · intro e
    have he := congrArg (det y) e
    simp [ha,hb] at he
    apply (mul_ne_zero (sub_pos.mpr h.2.1.2).ne' hn)
    linarith
  · intro e
    have he := congrArg (det x) e
    have hh : D.ba x y * det x y = 0 := by simpa [ha,hc] using he
    exact mul_ne_zero h.2.1.1.ne' h.1 hh
  · intro e
    have he := congrArg (det x) e
    have hh : D.bc x y * det x y = 0 := by simpa [hb,hc] using he
    exact mul_ne_zero h.2.2.1.1.ne' h.1 hh
lemma critical_bounce {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) (d : V) :
    HasDerivAt (fun t : ℝ => D.F (u+t • d) + D.F (v+t • d)) 0 0 ↔
      dot (D.g u) d + dot (D.g v) d = 0 := by
  have hd := (D.line_derivative hu d).add (D.line_derivative hv d)
  exact ⟨fun h => hd.unique h,fun h => h ▸ hd⟩
end Langi.Data
