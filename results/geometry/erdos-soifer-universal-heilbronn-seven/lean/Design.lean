import Triangle
import Mathlib.Data.Fin.VecNotation

open Set
noncomputable section
namespace Soifer

/-- Check the twenty increasing triples only once for both constructions. -/
private theorem test6 {P : Fin 6 → Fin 6 → Fin 6 → Prop}
    (h012 : P 0 1 2)
    (h013 : P 0 1 3)
    (h014 : P 0 1 4)
    (h015 : P 0 1 5)
    (h023 : P 0 2 3)
    (h024 : P 0 2 4)
    (h025 : P 0 2 5)
    (h034 : P 0 3 4)
    (h035 : P 0 3 5)
    (h045 : P 0 4 5)
    (h123 : P 1 2 3)
    (h124 : P 1 2 4)
    (h125 : P 1 2 5)
    (h134 : P 1 3 4)
    (h135 : P 1 3 5)
    (h145 : P 1 4 5)
    (h234 : P 2 3 4)
    (h235 : P 2 3 5)
    (h245 : P 2 4 5)
    (h345 : P 3 4 5)
    : ∀ i j k, i < j → j < k → P i j k := by
  intro i j k hij hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | assumption | exact absurd hij (by decide) | exact absurd hjk (by decide)

def regular : Fin 6 → Pt := ![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]

def design : Fin 6 → Pt :=
  ![(2/8,0),(6/8,0),(0,3/8),(6/8,2/8),(0,1),(2/8,4/8)]

theorem regular_area :
    ∀ i j k, i < j → j < k → 1 ≤ |br (regular i) (regular j) (regular k)| := by
  apply test6 (P := fun i j k => 1 ≤ |br (regular i) (regular j) (regular k)|)
  all_goals simp only [regular, Matrix.cons_val]; norm_num [br, det]

theorem design_area :
    ∀ i j k, i < j → j < k → 1/8 ≤ |br (design i) (design j) (design k)| := by
  apply test6 (P := fun i j k => 1/8 ≤ |br (design i) (design j) (design k)|)
  all_goals simp only [design, Matrix.cons_val]; norm_num [br, det]

theorem design_mem (i : Fin 6) : design i ∈ simplex := by
  fin_cases i <;> norm_num [simplex,design,Matrix.cons_val_succ',Matrix.cons_val_zero']

end Soifer
