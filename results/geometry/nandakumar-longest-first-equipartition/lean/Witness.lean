import Core
namespace GreedyCut
open Finset
noncomputable section
def A : Pt := (-2,3)
def B : Pt := (0,0)
def C : Pt := (2,0)
def D : Pt := (0,5)
def E : Pt := (2/3,0)
def X : Pt := (-20/21,85/21)
def Y : Pt := (-40/21,65/21)
def F : Pt := (-2/3,13/3)
def quad (i : Fin 4) : Pt := match i.val with | 0=>A | 1=>B | 2=>C | _=>D
def rem (i : Fin 4) : Pt := match i.val with | 0=>A | 1=>B | 2=>E | _=>D
def altRem (i : Fin 4) : Pt := match i.val with | 0=>A | 1=>B | 2=>C | _=>X
theorem quad_area2 : polygon2 quad=20 := by
  norm_num [polygon2,Fin.sum_univ_four,det,next,quad,A,B,C,D]
theorem rem_area2 : polygon2 rem=40/3 := by
  norm_num [polygon2,Fin.sum_univ_four,det,next,rem,A,B,E,D]
theorem alt_area2 : polygon2 altRem=40/3 := by
  norm_num [polygon2,Fin.sum_univ_four,det,next,altRem,A,B,C,X]
theorem quad_proper : proper quad := by
  intro i; fin_cases i <;> norm_num [quad,A,B,C,D,next,Prod.mk.injEq]
theorem rem_proper : proper rem := by
  intro i; fin_cases i <;> norm_num [rem,A,B,E,D,next,Prod.mk.injEq]
theorem alt_proper : proper altRem := by
  intro i; fin_cases i <;> norm_num [altRem,A,B,C,X,next,Prod.mk.injEq]
theorem greedy_first_pts :
    edge quad 1 (1/3)=E ∧ edge quad 3 0=D := by
  norm_num [edge,next,mix,quad,A,B,C,D,E]
theorem greedy_first_adm : admissible quad (20/3) 1 3 (1/3) 0 := by
  refine ⟨by decide,by norm_num,by norm_num,Or.inl ?_⟩
  norm_num [cap2,edge,det,mix,next,quad,A,B,C,D,Finset.sum_filter,Fin.sum_univ_four,Fin.lt_def]
theorem greedy_first_length : lenSq E D=229/9 := by norm_num [lenSq,E,D]
theorem greedy_second_pts : edge rem 1 0=B ∧ edge rem 3 (1/3)=F := by
  norm_num [edge,next,mix,rem,A,B,E,D,F]
theorem greedy_second_adm : admissible rem (20/3) 1 3 0 (1/3) := by
  refine ⟨by decide,by norm_num,by norm_num,Or.inl ?_⟩
  norm_num [cap2,edge,det,mix,next,rem,A,B,E,D,Finset.sum_filter,Fin.sum_univ_four,Fin.lt_def]
theorem greedy_second_length : lenSq B F=173/9 := by norm_num [lenSq,B,F]
theorem alt_first_pts : edge quad 1 1=C ∧ edge quad 3 (10/21)=X := by
  norm_num [edge,next,mix,quad,A,B,C,D,X]
theorem alt_first_adm : admissible quad (20/3) 1 3 1 (10/21) := by
  refine ⟨by decide,by norm_num,by norm_num,Or.inl ?_⟩
  norm_num [cap2,edge,det,mix,next,quad,A,B,C,D,Finset.sum_filter,Fin.sum_univ_four,Fin.lt_def]
theorem alt_first_length : lenSq C X=11069/441 := by norm_num [lenSq,C,X]
theorem alt_second_pts : edge altRem 1 1=C ∧ edge altRem 3 (10/11)=Y := by
  norm_num [edge,next,mix,altRem,A,B,C,X,Y]
theorem alt_second_adm : admissible altRem (20/3) 1 3 1 (10/11) := by
  refine ⟨by decide,by norm_num,by norm_num,Or.inl ?_⟩
  norm_num [cap2,edge,det,mix,next,altRem,A,B,C,X,Finset.sum_filter,Fin.sum_univ_four,Fin.lt_def]
theorem alt_second_length : lenSq C Y=10949/441 := by norm_num [lenSq,C,Y]
theorem strict_gain : Real.sqrt (229/9:ℝ)+Real.sqrt (173/9:ℝ) <
    Real.sqrt (11069/441:ℝ)+Real.sqrt (10949/441:ℝ) := by
  have H1 := Real.sq_sqrt (by norm_num : (0:ℝ)≤229/9)
  have H2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤173/9)
  have H3 := Real.sq_sqrt (by norm_num : (0:ℝ)≤11069/441)
  have H4 := Real.sq_sqrt (by norm_num : (0:ℝ)≤10949/441)
  have h1 : Real.sqrt (229/9:ℝ)<76/15 := by nlinarith [Real.sqrt_nonneg (229/9:ℝ)]
  have h2 : Real.sqrt (173/9:ℝ)<66/15 := by nlinarith [Real.sqrt_nonneg (173/9:ℝ)]
  have h3 : 49/10<Real.sqrt (11069/441:ℝ) := by
    by_contra! h
    have H := sq_le_sq' (show -(49/10:ℝ)≤Real.sqrt (11069/441:ℝ) by linarith [Real.sqrt_nonneg (11069/441:ℝ)]) h
    nlinarith only [H,H3]
  have h4 : 49/10<Real.sqrt (10949/441:ℝ) := by
    by_contra! h
    have H := sq_le_sq' (show -(49/10:ℝ)≤Real.sqrt (10949/441:ℝ) by linarith [Real.sqrt_nonneg (10949/441:ℝ)]) h
    nlinarith only [H,H4]
  linarith
end
end GreedyCut
