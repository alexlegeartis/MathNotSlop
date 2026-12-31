import Geometry
import Mathlib.Tactic.FinCases

noncomputable section
namespace Squares
open Set

structure Config where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace Config

def good (C : Config) : Prop :=
  0<C.a ∧ 0<C.b ∧ 0<C.c ∧ 0<C.d ∧ C.a+C.b<1 ∧ C.c+C.d<1

def near (ε : ℝ) (C : Config) : Prop :=
  C.a+C.b<ε ∧ C.c+C.d<ε

def p (C : Config) : Point := (C.a,C.c+C.d)
def q (C : Config) : Point := (C.a+C.b,C.c)
def orig : Point := (0,0)

def r1 (C : Config) : ℝ := (1-C.a)*(1-C.c-C.d)
def r2 (C : Config) : ℝ := (1-C.a-C.b)*(1-C.c)
def r3 (C : Config) : ℝ := (1-C.b)*(1-C.d)
def t (C : Config) : ℝ := (1-C.a-C.b)*(1-C.c-C.d)
def R1 (C : Config) : ℝ := pair orig C.p
def R2 (C : Config) : ℝ := pair orig C.q
def R3 (C : Config) : ℝ := pair C.p C.q
def U (C : Config) : ℝ := total orig C.p C.q

theorem overlap1 (C : Config) (h : C.good) : overlap orig C.p = C.r1 := by
  rcases h with ⟨ha,hb,hc,hd,hab,hcd⟩
  simp only [overlap, orig, p, square, zero_add, rect_inter,
    rect_area, r1]
  rw [max_eq_right (by linarith : 0 ≤ C.a), min_eq_left (by linarith : 1 ≤ C.a+1),
      max_eq_right (by linarith : 0 ≤ C.c+C.d),
      min_eq_left (by linarith : 1 ≤ C.c+C.d+1)]
  rw [max_eq_left (by linarith : 0 ≤ 1-C.a), max_eq_left (by linarith : 0 ≤ 1-(C.c+C.d))]
  ring

theorem overlap2 (C : Config) (h : C.good) : overlap orig C.q = C.r2 := by
  rcases h with ⟨ha,hb,hc,hd,hab,hcd⟩
  simp only [overlap, orig, q, square, zero_add, rect_inter,
    rect_area, r2]
  rw [max_eq_right (by linarith : 0 ≤ C.a+C.b), min_eq_left (by linarith : 1 ≤ C.a+C.b+1),
      max_eq_right (by linarith : 0 ≤ C.c),
      min_eq_left (by linarith : 1 ≤ C.c+1)]
  rw [max_eq_left (by linarith : 0 ≤ 1-(C.a+C.b)), max_eq_left (by linarith : 0 ≤ 1-C.c)]
  ring

theorem overlap3 (C : Config) (h : C.good) : overlap C.p C.q = C.r3 := by
  rcases h with ⟨ha,hb,hc,hd,hab,hcd⟩
  simp only [overlap, p, q, square, rect_inter,
    rect_area, r3]
  rw [max_eq_right (by linarith : C.a ≤ C.a+C.b),
      min_eq_left (by linarith : C.a+1 ≤ C.a+C.b+1),
      max_eq_left (by linarith : C.c ≤ C.c+C.d),
      min_eq_right (by linarith : C.c+1 ≤ C.c+C.d+1)]
  rw [max_eq_left (by linarith : 0 ≤ C.a+1-(C.a+C.b)),
      max_eq_left (by linarith : 0 ≤ C.c+1-(C.c+C.d))]
  ring

theorem overlapT (C : Config) (h : C.good) : triple orig C.p C.q = C.t := by
  rcases h with ⟨ha,hb,hc,hd,hab,hcd⟩
  simp only [triple, orig, p, q, square, zero_add, rect_inter,
    rect_area, t]
  rw [max_eq_right (by linarith : 0 ≤ C.a), min_eq_left (by linarith : 1 ≤ C.a+1),
      max_eq_right (by linarith : 0 ≤ C.c+C.d),
      min_eq_left (by linarith : 1 ≤ C.c+C.d+1)]
  rw [max_eq_right (by linarith : C.a ≤ C.a+C.b),
      min_eq_left (by linarith : 1 ≤ C.a+C.b+1),
      max_eq_left (by linarith : C.c ≤ C.c+C.d),
      min_eq_left (by linarith : 1 ≤ C.c+1)]
  rw [max_eq_left (by linarith : 0 ≤ 1-(C.a+C.b)),
      max_eq_left (by linarith : 0 ≤ 1-(C.c+C.d))]
  ring

theorem formula1 (C : Config) (h : C.good) : C.R1 = 2-C.r1 := by
  rw [R1, pair_formula, overlap1 C h]
theorem formula2 (C : Config) (h : C.good) : C.R2 = 2-C.r2 := by
  rw [R2, pair_formula, overlap2 C h]
theorem formula3 (C : Config) (h : C.good) : C.R3 = 2-C.r3 := by
  rw [R3, pair_formula, overlap3 C h]
theorem formulaU (C : Config) (h : C.good) :
    C.U = 3-C.r1-C.r2-C.r3+C.t := by
  rw [U, total_formula, overlap1 C h, overlap2 C h, overlap3 C h, overlapT C h]

def point (C : Config) : Fin 3 → Point := ![orig,C.p,C.q]

theorem area_order (A B : Config) (h1 : A.R1 < B.R1)
    (h2 : A.R2 < B.R2) (h3 : A.R3 < B.R3) :
    ∀ i j : Fin 3, i ≠ j → pair (A.point i) (A.point j) < pair (B.point i) (B.point j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [point]
  · exact h1
  · exact h2
  · rw [pair_symm A.p orig, pair_symm B.p orig]; exact h1
  · exact h3
  · rw [pair_symm A.q orig, pair_symm B.q orig]; exact h2
  · rw [pair_symm A.q A.p, pair_symm B.q B.p]; exact h3

end Config
end Squares
