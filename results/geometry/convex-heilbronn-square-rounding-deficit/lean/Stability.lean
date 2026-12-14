import Endpoints
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace OSP.HeilbronnRounding
open scoped BigOperators

def cross (u v : ℝ × ℝ) : ℝ := u.1*v.2-u.2*v.1
def move (u v : ℝ × ℝ) : ℝ := |u.1-v.1|+|u.2-v.2|
def unitBox (u : ℝ × ℝ) : Prop := |u.1|≤1 ∧ |u.2|≤1

theorem cross_move_left (u u' v : ℝ × ℝ) (hv : unitBox v) :
    |cross u v-cross u' v|≤move u u' := by
  have h : cross u v-cross u' v = (u.1-u'.1)*v.2-(u.2-u'.2)*v.1 := by
    unfold cross
    ring
  rw [h]
  unfold move
  calc
    _ ≤ |(u.1-u'.1)*v.2|+|(u.2-u'.2)*v.1| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul]
      linarith only [mul_le_mul_of_nonneg_left hv.2 (abs_nonneg (u.1-u'.1)),
        mul_le_mul_of_nonneg_left hv.1 (abs_nonneg (u.2-u'.2))]

theorem cross_move_right (u v v' : ℝ × ℝ) (hu : unitBox u) :
    |cross u v-cross u v'|≤move v v' := by
  have h : cross u v-cross u v' = -(cross v u-cross v' u) := by
    unfold cross
    ring
  rw [h,abs_neg]
  exact cross_move_left v v' u hu

theorem cycle_move {ι : Type*} [Fintype ι] (next : Equiv.Perm ι)
    (u v : ι→ℝ × ℝ) (hu : ∀i,unitBox (u i)) (hv : ∀i,unitBox (v i)) :
    ∑ i, |cross (u i) (u (next i))-cross (v i) (v (next i))| ≤
    2*∑ i, move (u i) (v i) := by
  calc
    _ ≤ ∑ i, (move (u i) (v i) + move (u (next i)) (v (next i))) := by
      apply Finset.sum_le_sum
      intro i _
      exact (abs_sub_le _ (cross (v i) (u (next i))) _).trans
        (add_le_add (cross_move_left _ _ _ (hu _)) (cross_move_right _ _ _ (hv _)))
    _ = _ := by
      rw [Finset.sum_add_distrib, Equiv.sum_comp next (fun i => move (u i) (v i))]
      ring

theorem diamond_side_steps (k : ℕ) (t : ℕ→ℝ) (h0 : t 0=0) (h1 : t k=1) :
    ∑ i ∈ Finset.range k, cross (1-t i,t i) (1-t (i+1),t (i+1))=1 := by
  have h (j : ℕ) : cross (1-t j,t j) (1-t (j+1),t (j+1))=t (j+1)-t j := by
    unfold cross
    ring
  simp_rw [h]
  rw [Finset.sum_range_sub,h1,h0,sub_zero]

theorem geometric_cap {ι : Type*} (s : Finset ι) (z : ι→ℝ)
    (hs : s.Nonempty) (hz : ∀i∈s,0≤z i) :
    (∏ i∈s,z i)^(1/(s.card:ℝ)) ≤ (∑ i∈s,z i)/(s.card:ℝ) := by
  have hcard : 0<(s.card:ℝ) := by exact_mod_cast hs.card_pos
  have H := Real.geom_mean_le_arith_mean s (fun _ => (1:ℝ)) z
    (fun _ _ => by norm_num) (by simpa using hcard) hz
  simpa [one_div] using H

#print axioms cycle_move
#print axioms diamond_side_steps
#print axioms geometric_cap
end OSP.HeilbronnRounding
