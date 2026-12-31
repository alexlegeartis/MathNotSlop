import Config
import Mathlib.Tactic.IntervalCases

noncomputable section
namespace Squares
open Set Config

def A : Config := ⟨1/14,8/14,6/14,1/14⟩
def B : Config := ⟨4/14,7/14,2/14,3/14⟩

theorem goodA : A.good := by norm_num [A,Config.good]
theorem goodB : B.good := by norm_num [B,Config.good]

theorem exactA :
    A.R1 = 2-91/196 ∧ A.R2 = 2-40/196 ∧ A.R3 = 2-78/196 ∧ A.U = 414/196 := by
  rw [A.formula1 goodA,A.formula2 goodA,A.formula3 goodA,A.formulaU goodA]
  norm_num [A,r1,r2,r3,t]

theorem exactB :
    B.R1 = 2-90/196 ∧ B.R2 = 2-36/196 ∧ B.R3 = 2-77/196 ∧ B.U = 412/196 := by
  rw [B.formula1 goodB,B.formula2 goodB,B.formula3 goodB,B.formulaU goodB]
  norm_num [B,r1,r2,r3,t]

theorem witness :
    A.R1 < B.R1 ∧ A.R2 < B.R2 ∧ A.R3 < B.R3 ∧ B.U < A.U ∧ A.U-B.U = 1/98 := by
  rcases exactA with ⟨h1,h2,h3,h4⟩
  rcases exactB with ⟨j1,j2,j3,j4⟩
  rw [h1,h2,h3,h4,j1,j2,j3,j4]
  norm_num

def unionArea {n : ℕ} (f : Fin n → Point) : ℝ := area (⋃ i, square (f i))

theorem unionArea0 (f : Fin 0 → Point) : unionArea f = 0 := by
  simp [unionArea,area]

theorem unionArea1 (f : Fin 1 → Point) : unionArea f = 1 := by
  have h : (⋃ i, square (f i)) = square (f 0) := by
    ext x; simp only [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      fin_cases i
      exact hi
    · exact fun h => ⟨0,h⟩
  rw [unionArea,h,square_area]

theorem unionArea2 (f : Fin 2 → Point) : unionArea f = pair (f 0) (f 1) := by
  unfold unionArea pair
  congr 1
  ext x; simp only [mem_iUnion,mem_union]
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩

theorem unionArea3 (f : Fin 3 → Point) : unionArea f = total (f 0) (f 1) (f 2) := by
  unfold unionArea total
  congr 1
  ext x; simp only [mem_iUnion,mem_union]
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · rintro ((h|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

theorem point_area (C : Config) : unionArea C.point = C.U := by
  rw [unionArea3]
  rfl

def Failure (n : ℕ) : Prop :=
  ∃ A B : Fin n → Point,
    (∀ i j, i ≠ j → pair (A i) (A j) < pair (B i) (B j)) ∧ unionArea B < unionArea A

theorem capoyleas_pach : Failure 3 := by
  rcases witness with ⟨h1,h2,h3,h4,_⟩
  refine ⟨A.point,B.point,A.area_order B h1 h2 h3,?_⟩
  rw [point_area,point_area]
  exact h4

theorem minimal (n : ℕ) (hn : n < 3) : ¬ Failure n := by
  intro h
  interval_cases n
  · obtain ⟨A,B,_,j⟩ := h
    rw [unionArea0,unionArea0] at j
    exact (lt_irrefl _ j)
  · obtain ⟨A,B,_,j⟩ := h
    rw [unionArea1,unionArea1] at j
    exact (lt_irrefl _ j)
  · obtain ⟨A,B,h,j⟩ := h
    rw [unionArea2,unionArea2] at j
    exact not_lt_of_ge j.le (h 0 1 (by decide))

-- If the original's wording includes the diagonal, its premise is impossible for n>0.
theorem diagonal_impossible {n : ℕ} (hn : 0<n) (A B : Fin n → Point) :
    ¬ (∀ i j, pair (A i) (A j) < pair (B i) (B j)) := by
  intro h
  let i : Fin n := ⟨0,hn⟩
  have h' := h i i
  rw [pair_self, pair_self] at h'
  exact lt_irrefl _ h'

end Squares
