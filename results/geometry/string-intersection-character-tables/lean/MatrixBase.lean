import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic
namespace StringIP
open Matrix
abbrev F := ZMod 13
instance : Fact (Nat.Prime 13) := ⟨by decide⟩
abbrev Raw := Matrix (Fin 2) (Fin 2) F
abbrev SL := Matrix.SpecialLinearGroup (Fin 2) F
abbrev H := Matrix.ProjectiveSpecialLinearGroup (Fin 2) F
def mat (a b c d : F) : Raw := !![a,b;c,d]
lemma mat_det (a b c d:F) : (mat a b c d).det=a*d-b*c := by
  simp [mat,Matrix.det_fin_two]
lemma mat_mul (a b c d e f g h:F) :
    mat a b c d * mat e f g h = mat (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat,Matrix.mul_apply,Fin.sum_univ_two]
lemma mat_one : (1:Raw)=mat 1 0 0 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [mat]
lemma mat_neg (a b c d:F) : -mat a b c d=mat (-a) (-b) (-c) (-d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat]
def A : SL := ⟨mat 5 0 0 8,by rw [mat_det]; decide⟩
def C : SL := ⟨mat 0 12 1 0,by rw [mat_det]; decide⟩
def Bp : SL := ⟨mat 3 2 8 10,by rw [mat_det]; decide⟩
def Bm : SL := ⟨mat 4 1 9 9,by rw [mat_det]; decide⟩
def proj : SL →* H := QuotientGroup.mk' (Subgroup.center SL)
abbrev a : H := proj A
abbrev c : H := proj C
abbrev bp : H := proj Bp
abbrev bm : H := proj Bm
lemma proj_one_iff (g:SL) : proj g = 1 ↔ g ∈ Subgroup.center SL :=
  QuotientGroup.eq_one_iff g
lemma center_raw (g : SL) :
    g ∈ Subgroup.center SL ↔ (g:Raw)=1 ∨ (g:Raw)=-1 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r,hr,he⟩
    have hr' : r^2=1 := by simpa using hr
    have HH : (r-1)*(r+1)=0 := by linear_combination hr'
    rcases mul_eq_zero.mp HH with h|h
    · have h' : r=1 := sub_eq_zero.mp h
      left; rw [←he,h']; simp
    · have h' : r=-1 := eq_neg_of_add_eq_zero_left h
      right; rw [←he,h']; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar]
  · rintro (h|h)
    · exact ⟨1,by simp,by simpa using h.symm⟩
    · refine ⟨-1,by norm_num,?_⟩
      rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar]
lemma proj_one_raw (g:SL) :
    proj g=1 ↔ (g:Raw)=1 ∨ (g:Raw)=-1 := (proj_one_iff g).trans (center_raw g)
lemma proj_pow_one (g : SL) (n : ℕ) :
    (proj g)^n=1 ↔ (g:Raw)^n=1 ∨ (g:Raw)^n=-1 := by
  rw [←map_pow,proj_one_raw,Matrix.SpecialLinearGroup.coe_pow]
lemma proj_eq_neg (g h : SL) (e : (g:Raw)=-(h:Raw)) : proj g=proj h := by
  have E : g = (-1:SL)*h := by
    apply Subtype.ext
    simpa [Matrix.SpecialLinearGroup.coe_mul] using e
  have h1 : proj (-1:SL)=1 := (proj_one_raw _).mpr (Or.inr (by simp))
  rw [E,map_mul,h1,one_mul]
lemma proj_ne_one_raw (g:SL) (h1:(g:Raw)≠1) (h2:(g:Raw)≠-1) : proj g≠1 := by
  change ¬proj g=1
  rw [proj_one_raw]; exact not_or.mpr ⟨h1,h2⟩
end StringIP
