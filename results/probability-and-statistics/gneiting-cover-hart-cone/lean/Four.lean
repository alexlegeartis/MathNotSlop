import Algebra
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
open scoped ENNReal BigOperators
open Set MeasureTheory Function
namespace CoverHart
noncomputable section

/-- The actual four-point example, labelled 0,1,2,3. -/
def special (r : ℝ) : Loss (Fin 4) := fun i j=>
  if i=j then 0 else if (i=0∧j=1)∨(i=1∧j=0) then r else 1

theorem special_nonneg {r : ℝ} (hr : 0≤r) : Nonneg (special r) := by
  intro i j
  unfold special
  split_ifs <;> linarith

theorem special_diag (r : ℝ) : DiagonalZero (special r) := fun _=>by simp [special]

theorem special_sym (r : ℝ) : SymmetricLoss (special r) := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [special]

theorem special_edge (r : ℝ) : special r 0 1=r := by norm_num [special]

theorem sum_four (p : Fin 4→ℝ) : ∑i,p i=p 0+p 1+p 2+p 3 := by
  simp [Fin.sum_univ_succ]; ring

theorem quad_four (r : ℝ) (p : Fin 4→ℝ) :
    quad (special r) p=2*r*p 0*p 1+2*p 2*p 3+2*(p 0+p 1)*(p 2+p 3) := by
  unfold quad mean
  simp_rw [sum_four]
  simp (disch := decide) [special]
  ring

theorem mean_four_0 (r : ℝ) (p : Fin 4→ℝ) : mean (special r) p 0=r*p 1+p 2+p 3 := by
  rw [mean,sum_four]
  simp (disch := decide) [special]
  <;> ring
theorem mean_four_1 (r : ℝ) (p : Fin 4→ℝ) : mean (special r) p 1=r*p 0+p 2+p 3 := by
  rw [mean,sum_four]
  simp (disch := decide) [special]
  <;> ring
theorem mean_four_2 (r : ℝ) (p : Fin 4→ℝ) : mean (special r) p 2=p 0+p 1+p 3 := by
  rw [mean,sum_four]
  simp (disch := decide) [special]
  <;> ring
theorem mean_four_3 (r : ℝ) (p : Fin 4→ℝ) : mean (special r) p 3=p 0+p 1+p 2 := by
  rw [mean,sum_four]
  simp (disch := decide) [special]
  <;> ring

theorem anchor_four_0 (r : ℝ) (p : Fin 4→ℝ) :
    anchorQuad (special r) 0 p=
    2*r*(p 1)^2+2*(p 2)^2+2*(p 3)^2+2*r*p 1*p 2+2*r*p 1*p 3+2*p 2*p 3 := by
  rw [anchorQuad_eq,sum_four,mean_four_0,quad_four]; ring
theorem anchor_four_1 (r : ℝ) (p : Fin 4→ℝ) :
    anchorQuad (special r) 1 p=
    2*r*(p 0)^2+2*(p 2)^2+2*(p 3)^2+2*r*p 0*p 2+2*r*p 0*p 3+2*p 2*p 3 := by
  rw [anchorQuad_eq,sum_four,mean_four_1,quad_four]; ring
theorem anchor_four_2 (r : ℝ) (p : Fin 4→ℝ) :
    anchorQuad (special r) 2 p=
    2*(p 0-p 1)^2+2*(4-r)*p 0*p 1+2*(p 3)^2+2*p 0*p 3+2*p 1*p 3 := by
  rw [anchorQuad_eq,sum_four,mean_four_2,quad_four]; ring
theorem anchor_four_3 (r : ℝ) (p : Fin 4→ℝ) :
    anchorQuad (special r) 3 p=
    2*(p 0-p 1)^2+2*(4-r)*p 0*p 1+2*(p 2)^2+2*p 0*p 2+2*p 1*p 2 := by
  rw [anchorQuad_eq,sum_four,mean_four_3,quad_four]; ring

theorem four_CH_iff (r : ℝ) : FiniteCH (special r) ↔ 0≤r ∧ r≤4 := by
  rw [copositive_iff]
  constructor
  · rintro ⟨hn,hd,h⟩
    refine ⟨by simpa [special_edge] using hn 0 1,?_⟩
    let p : Fin 4→ℝ := fun i=>if i=0∨i=1 then 1 else 0
    have H := h 2 p (fun i=>by fin_cases i <;> norm_num [p])
    rw [anchor_four_2] at H
    simp (disch := decide) [p] at H
    linarith
  · rintro ⟨hr,hr4⟩
    refine ⟨special_nonneg hr,special_diag r,fun a p hp=>?_⟩
    have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
    have h4 : 0≤4-r := sub_nonneg.mpr hr4
    fin_cases a
    · change 0≤anchorQuad (special r) 0 p; rw [anchor_four_0]; positivity
    · change 0≤anchorQuad (special r) 1 p; rw [anchor_four_1]; positivity
    · change 0≤anchorQuad (special r) 2 p; rw [anchor_four_2]; positivity
    · change 0≤anchorQuad (special r) 3 p; rw [anchor_four_3]; positivity

theorem quad_four_zero_sum (r : ℝ) (p : Fin 4→ℝ) (hp : ∑i,p i=0) :
    quad (special r) p=
      (r-3)/2*(p 0+p 1)^2-r/2*(p 0-p 1)^2-1/2*(p 2-p 3)^2 := by
  have hs : p 2+p 3= -(p 0+p 1) := by rw [sum_four] at hp; linarith
  calc
    _ = r/2*((p 0+p 1)^2-(p 0-p 1)^2)+1/2*((p 2+p 3)^2-(p 2-p 3)^2)+
        2*(p 0+p 1)*(p 2+p 3) := by rw [quad_four]; ring
    _ = _ := by rw [hs]; ring

def contrast : Fin 4→ℝ := fun i=>if i=0∨i=1 then 1 else -1
theorem contrast_sum : ∑i,contrast i=0 := by
  rw [sum_four]
  simp (disch := decide) [contrast]
  <;> norm_num

theorem four_CND_iff (r : ℝ) : NegDef (special r)↔0≤r∧r≤3 := by
  rw [negDef_iff_direct]
  constructor
  · rintro ⟨hn,hd,hs,h⟩
    refine ⟨by simpa [special_edge] using hn 0 1,?_⟩
    have H:=h contrast contrast_sum
    rw [quad_four] at H
    simp (disch := decide) [contrast] at H
    linarith
  · rintro ⟨hr,hr3⟩
    refine ⟨special_nonneg hr,special_diag r,special_sym r,fun p hp=>?_⟩
    rw [quad_four_zero_sum r p hp]
    have h1 : (r-3)/2*(p 0+p 1)^2≤0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0≤r/2*(p 0-p 1)^2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h3 : 0≤1/2*(p 2-p 3)^2 := by positivity
    linarith

end
end CoverHart
