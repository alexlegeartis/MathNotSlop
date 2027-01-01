module
public import Support
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FieldSimp
@[expose] public section
open scoped Matrix BigOperators
open Matrix Finset
namespace TetraGeom

def Xrot (c s : ℝ) : M := !![1,0,0;0,c,-s;0,s,c]
def Yrot (c s : ℝ) : M := !![c,0,s;0,1,0;-s,0,c]
def Zrot (c s : ℝ) : M := !![c,-s,0;s,c,0;0,0,1]

theorem Xproper {c s : ℝ} (h : c^2+s^2=1) : Proper (Xrot c s) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Xrot,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply] <;> nlinarith
  · rw [Matrix.det_fin_three]
    simp [Xrot]
    nlinarith
theorem Yproper {c s : ℝ} (h : c^2+s^2=1) : Proper (Yrot c s) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Yrot,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply] <;> nlinarith
  · rw [Matrix.det_fin_three]
    simp [Yrot]
    nlinarith
theorem Zproper {c s : ℝ} (h : c^2+s^2=1) : Proper (Zrot c s) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Zrot,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply] <;> nlinarith
  · rw [Matrix.det_fin_three]
    simp [Zrot]
    nlinarith

theorem ortho_mul {A B : M} (hA : Ortho A) (hB : Ortho B) : Ortho (A*B) := by
  unfold Ortho at *
  rw [Matrix.transpose_mul,←Matrix.mul_assoc,Matrix.mul_assoc Bᵀ, hA,Matrix.mul_one,hB]
theorem proper_mul {A B : M} (hA : Proper A) (hB : Proper B) : Proper (A*B) := by
  refine ⟨ortho_mul hA.1 hB.1,?_⟩
  rw [Matrix.det_mul,hA.2,hB.2,mul_one]
theorem proper_transpose {A : M} (hA : Proper A) : Proper Aᵀ := by
  refine ⟨?_,by rw [Matrix.det_transpose,hA.2]⟩
  unfold Ortho
  rw [Matrix.transpose_transpose]
  exact ortho_right hA.1
theorem proper_one : Proper (1:M) := by simp [Proper,Ortho]

def six (c s : ℝ) : Fin 6→M := ![Xrot c s,Xrot c (-s),Yrot c s,Yrot c (-s),Zrot c s,Zrot c (-s)]
theorem six_proper {c s : ℝ} (h : c^2+s^2=1) (i : Fin 6) : Proper (six c s i) := by
  have hn : c^2+(-s)^2=1 := by nlinarith
  fin_cases i
  · exact Xproper h
  · exact Xproper hn
  · exact Yproper h
  · exact Yproper hn
  · exact Zproper h
  · exact Zproper hn

theorem six_sum (c s : ℝ) : ∑ i : Fin 6,six c s i=(2+4*c) • (1:M) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ,six,Xrot,Yrot,Zrot,Matrix.one_apply] <;> ring

noncomputable def ratC (t : ℝ) : ℝ := (1-t^2)/(1+t^2)
noncomputable def ratS (t : ℝ) : ℝ := (2*t)/(1+t^2)
theorem rat_denom_pos (t : ℝ) : 0<1+t^2 := by nlinarith [sq_nonneg t]
theorem rat_circle (t : ℝ) : ratC t^2+ratS t^2=1 := by
  unfold ratC ratS
  field_simp [ne_of_gt (rat_denom_pos t)]
  <;> ring
theorem ratC_lt_one {t : ℝ} (ht : t≠0) : ratC t<1 := by
  unfold ratC
  apply (div_lt_iff₀ (rat_denom_pos t)).mpr
  nlinarith [sq_pos_of_ne_zero ht]
theorem six_zero (i : Fin 6) : six (ratC 0) (ratS 0) i=1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [six,ratC,ratS,Xrot,Yrot,Zrot,Matrix.one_apply]

#print axioms TetraGeom.six_sum
#print axioms TetraGeom.six_proper
end TetraGeom
