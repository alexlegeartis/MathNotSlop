import Drift
namespace CMVW
open Real
variable {n : ℕ} {y : ℝ} {z : ℝ → ℝ}
lemma avg_contract (hz : z=W ∨ z=V) (hn : 801 ≤ n)
    (hy : |y| ≤ ((n:ℝ)-1)/2) :
    avg (fun i => exp (z (next n y (step y i))/32)) ≤
      (255/256)*exp (z y/32)+exp (4/32) := by
  rw [avg_cut (fun x => exp (z x/32))]
  exact contract (prob_bounds y).1 (prob_bounds y).2
    (exc_jump hz (jump (by omega : 1 ≤ n) hy (d:=1) (by norm_num)))
    (exc_jump hz (jump (by omega : 1 ≤ n) hy (d:=-1) (by norm_num)))
    (drift2 hz hn hy)
lemma avg_sq_drift (hz : z=W ∨ z=V) (hn : 801 ≤ n)
    (hy : |y| ≤ ((n:ℝ)-1)/2) :
    avg (fun i => z (next n y (step y i))^2-z y^2) ≤ 17-z y/2 := by
  rw [avg_cut (fun x => z x^2-z y^2)]
  have h : 0 ≤ z y := by rcases hz with rfl|rfl <;> exact le_max_right _ _
  exact sq_drift (prob_bounds y).1 (prob_bounds y).2 h
    (exc_jump hz (jump (by omega : 1 ≤ n) hy (d:=1) (by norm_num)))
    (exc_jump hz (jump (by omega : 1 ≤ n) hy (d:=-1) (by norm_num)))
    (drift2 hz hn hy)
lemma avg_drift (hz : z=W ∨ z=V) (hn : 801 ≤ n)
    (hy : |y| ≤ ((n:ℝ)-1)/2) (h : 2 ≤ z y) :
    avg (fun i => z (next n y (step y i))-z y) ≤ -1/4 := by
  rw [avg_cut (fun x => z x-z y)]
  exact drift2 hz hn hy h
end CMVW
