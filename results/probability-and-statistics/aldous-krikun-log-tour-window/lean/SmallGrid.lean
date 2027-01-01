import Grid
import Route
open Metric
namespace AK
noncomputable section
lemma small_grid {d : ℕ} (hd : 1 ≤ d) (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ z : Fin m → GridPoint d,
      Pairwise (fun i j => Disjoint (closedBall (z i) (a/32)) (closedBall (z j) (a/32))) ∧
      ∀ x : Fin m → GridPoint d, (∀ i, dist (x i) (z i) ≤ a/32) →
        route 0 (List.ofFn x) 0 ≤ a*m := by
  let e : Fin d := ⟨0,hd⟩
  let w : ℕ → GridPoint d := fun k => EuclideanSpace.single e ((k:ℝ)*a/8)
  have hw (i j : ℕ) : dist (w i) (w j) = |(i:ℝ)*a/8 - (j:ℝ)*a/8| := by
    unfold w
    rw [EuclideanSpace.dist_single_same,Real.dist_eq]
  have sep (i j : ℕ) (h : i < j) : a/16 < dist (w i) (w j) := by
    rw [hw]
    have H : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
    exact lt_of_lt_of_le (by linarith [mul_le_mul_of_nonneg_right H ha.le] :
      a/16 < -((i:ℝ)*a/8 - (j:ℝ)*a/8)) (neg_le_abs _)
  let z (i : Fin m) := w (i.val+1)
  refine ⟨z,?_,?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x h1 h2
    have H : dist (z i) (z j) ≤ a/16 := by
      have h := dist_triangle (z i) x (z j)
      rw [dist_comm (z i) x] at h
      linarith [mem_closedBall.mp h1,mem_closedBall.mp h2]
    rcases lt_or_gt_of_ne hij with h|h
    · exact (not_lt_of_ge H) (sep (i.val+1) (j.val+1) (Nat.succ_lt_succ h))
    · rw [dist_comm] at H
      exact (not_lt_of_ge H) (sep (j.val+1) (i.val+1) (Nat.succ_lt_succ h))
  · have aux (n k : ℕ) (u : GridPoint d) (x : Fin n → GridPoint d)
        (hu : dist u (w k) ≤ a/32)
        (hx : ∀ i, dist (x i) (w (k+i.val+1)) ≤ a/32) :
        route u (List.ofFn x) 0 ≤ dist u 0 + a*n := by
      induction n generalizing k u with
      | zero => simp [route]
      | succ n ih =>
        have h0 : dist (x 0) (w (k+1)) ≤ a/32 := by simpa using hx 0
        have hstep : dist (w k) (w (k+1)) ≤ a/8 := by
          rw [hw,Nat.cast_add,Nat.cast_one,abs_le]
          constructor <;> linarith
        have hux : dist u (x 0) ≤ a/4 := by
          have ht := dist_triangle (w k) (w (k+1)) (x 0)
          rw [dist_comm (w (k+1)) (x 0)] at ht
          linarith [dist_triangle u (w k) (x 0)]
        have hh := ih (k+1) (x 0) (fun i => x i.succ) h0 (by
          intro i
          change dist (x i.succ) (w (k+1+i.val+1)) ≤ _
          rw [show k+1+i.val+1 = k+i.succ.val+1 by simp only [Fin.val_succ]; omega]
          exact hx i.succ)
        have ht := dist_triangle (x 0) u 0
        rw [dist_comm (x 0) u] at ht
        rw [List.ofFn_succ,route,Nat.cast_succ]
        linarith
    intro x hx
    have hz : dist (0 : GridPoint d) (w 0) ≤ a/32 := by
      rw [dist_comm,dist_zero_right]
      unfold w
      rw [EuclideanSpace.norm_single]
      simp only [Nat.cast_zero,zero_mul,zero_div,norm_zero]
      linarith
    simpa using aux m 0 0 x hz (by simpa only [zero_add] using hx)
end
end AK
