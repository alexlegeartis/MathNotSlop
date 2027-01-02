import Base
import Mathlib.Tactic.LinearCombination
noncomputable section
open Filter Set Topology
namespace CSS

def normSq (v : ℝ × ℝ) : ℝ := v.1^2+v.2^2

theorem normSq_nonneg (v : ℝ × ℝ) : 0 ≤ normSq v := by
  unfold normSq
  positivity

theorem normSq_step (b : Bool) (v : ℝ×ℝ) :
    normSq (step b v) ≤ phi^2 * normSq v := by
  rcases v with ⟨x,y⟩
  cases b
  · have E : phi*(phi^2*(x^2+y^2)-(x^2+(x+y)^2)) = (x-phi*y)^2 := by
      linear_combination ((phi+1)*x^2+phi*y^2)*phi_sq
    have H := sq_nonneg (x-phi*y)
    rw [← E] at H
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right H phi_pos)
  · have E : phi*(phi^2*(x^2+y^2)-((x+y)^2+y^2)) = (y-phi*x)^2 := by
      linear_combination ((phi+1)*y^2+phi*x^2)*phi_sq
    have H := sq_nonneg (y-phi*x)
    rw [← E] at H
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right H phi_pos)

theorem normSq_double_same (b : Bool) (v : ℝ×ℝ) :
    normSq (step b (step b v)) ≤ 6 * normSq v := by
  rcases v with ⟨x,y⟩
  cases b <;> simp only [step,Bool.false_eq_true,if_false,if_true,normSq] <;>
    nlinarith [sq_nonneg (x-2*y),sq_nonneg (y-2*x),sq_nonneg x,sq_nonneg y]

def nstep (b : Bool) (v : ℝ×ℝ) : ℝ×ℝ :=
  ((step b v).1 / phi,(step b v).2 / phi)

theorem nstep_positive (b : Bool) (v : ℝ×ℝ) (h : 0 < v.1 ∧ 0 < v.2) :
    0 < (nstep b v).1 ∧ 0 < (nstep b v).2 := by
  exact ⟨div_pos (step_positive b v h).1 phi_pos,div_pos (step_positive b v h).2 phi_pos⟩

theorem normSq_nstep_eq (b : Bool) (v : ℝ×ℝ) :
    normSq (nstep b v) = normSq (step b v)/phi^2 := by
  simp only [normSq,nstep,div_pow,add_div]

theorem normSq_nstep (b : Bool) (v : ℝ×ℝ) :
    normSq (nstep b v) ≤ normSq v := by
  rw [normSq_nstep_eq,div_le_iff₀ (pow_pos phi_pos _),mul_comm]
  exact normSq_step b v

def q : ℝ := 6 / phi^4

theorem q_pos : 0 < q := by unfold q; positivity

theorem q_lt_one : q < 1 := (div_lt_one₀ (pow_pos phi_pos _)).mpr phi_four

theorem normSq_nstep_double (b : Bool) (v : ℝ×ℝ) :
    normSq (nstep b (nstep b v)) = normSq (step b (step b v))/phi^4 := by
  rcases v with ⟨x,y⟩
  cases b <;> simp only [normSq,nstep,step,Bool.false_eq_true,if_false,if_true] <;>
    field_simp [phi_pos.ne'] <;> ring

theorem normSq_nstep_same (b : Bool) (v : ℝ×ℝ) :
    normSq (nstep b (nstep b v)) ≤ q * normSq v := by
  rw [normSq_nstep_double,q]
  apply (div_le_iff₀ (pow_pos phi_pos 4)).mpr
  have E : 6/phi^4 * normSq v * phi^4 = 6 * normSq v := by field_simp [phi_pos.ne']
  rw [E]
  exact normSq_double_same b v

/-- Pair state divided by φⁿ, recursively from the binary digits after the leading one. -/
def run (d : ℕ→Bool) : ℕ→ℝ×ℝ
  | 0 => (1,1)
  | n+1 => nstep (d n) (run d n)

theorem run_pos (d : ℕ→Bool) (n : ℕ) :
    0 < (run d n).1 ∧ 0 < (run d n).2 := by
  induction n with
  | zero => norm_num [run]
  | succ n ih => exact nstep_positive _ _ ih

theorem normSq_run_anti (d : ℕ→Bool) : Antitone (fun n => normSq (run d n)) := by
  apply antitone_nat_of_succ_le
  intro n
  exact normSq_nstep _ _

end CSS
