import Geometry
import Mathlib.LinearAlgebra.Matrix.SchurComplement
namespace BBN
open Matrix Finset
open scoped RealInnerProductSpace BigOperators

noncomputable def eVec (k : Nat) (i : Fin k) : ED k := EuclideanSpace.single i 1

theorem eVec_inner (k : Nat) (i j : Fin k) :
    ⟪eVec k i,eVec k j⟫=(if i=j then 1 else 0) := by
  simp [eVec,EuclideanSpace.inner_single_left,PiLp.single_apply,eq_comm]

theorem eVec_norm (k : Nat) (i : Fin k) : ‖eVec k i‖=1 := by simp [eVec]

theorem eVec_dist_sq (k : Nat) (i j : Fin k) (hij : i≠j) :
    ‖eVec k i-eVec k j‖^2=2 := by rw [norm_sub_sq_real,eVec_norm,eVec_norm,eVec_inner,if_neg hij]; norm_num

theorem regular_gram (d : Nat) :
    Matrix.gram ℝ (edges (eVec (d+1))) =
      (1:Matrix (Fin d) (Fin d) ℝ)+Matrix.replicateCol Unit 1*Matrix.replicateRow Unit 1 := by
  ext i j
  simp only [Matrix.gram_apply,edges,inner_sub_left,inner_sub_right,eVec_inner]
  simp [Matrix.add_apply,Matrix.one_apply,Matrix.mul_apply,Matrix.replicateCol_apply,Matrix.replicateRow_apply]
  exact (Fin.succ_ne_zero j).symm

theorem regular_raw_sq (d : Nat) :
    rawVolume (eVec (d+1))^2=d+1 := by
  rw [raw_sq,regular_gram,Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct]
  ring

theorem raw_smul {d : Nat} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin (d+1)→E) (r : ℝ) (hr : 0≤r) :
    rawVolume (fun i=>r • p i)=r^d*rawVolume p := by
  have H := volume_smul p r hr
  unfold volume at H
  exact (div_left_inj' (ne_of_gt (factorial_pos d))).mp (by rwa [←mul_div_assoc] at H)

theorem raw_translate {d : Nat} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin (d+1)→E) (a : E) :
    rawVolume (fun i=>p i-a)=rawVolume p := by
  have H := volume_translate p a
  unfold volume at H
  exact (div_left_inj' (ne_of_gt (factorial_pos d))).mp H

noncomputable def centerVec (d : Nat) : ED (d+1) :=
    WithLp.toLp 2 (fun _ : Fin (d+1)=>(1/(d+1:ℝ)))

theorem centerVec_norm_sq (d : Nat) : ‖centerVec d‖^2=1/(d+1:ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [centerVec]
  have h : (0:ℝ)<(d+1:ℝ) := by positivity
  field_simp <;> ring

theorem inner_centerVec (d : Nat) (i : Fin (d+1)) :
    ⟪eVec (d+1) i,centerVec d⟫=1/(d+1:ℝ) := by
  simp [eVec,centerVec,EuclideanSpace.inner_single_left]

theorem eVec_centered_norm_sq (d : Nat) (i : Fin (d+1)) :
    ‖eVec (d+1) i-centerVec d‖^2=(d:ℝ)/(d+1:ℝ) := by
  rw [norm_sub_sq_real,eVec_norm,inner_centerVec,centerVec_norm_sq]
  have h : (0:ℝ)<(d+1:ℝ) := by positivity
  field_simp <;> ring

noncomputable def regularPoints (d : Nat) (r : ℝ) (i : Fin (d+1)) : ED (d+1) :=
    r • eVec (d+1) i

noncomputable def centeredPoints (d : Nat) (r : ℝ) (i : Fin (d+1)) : ED (d+1) :=
    r • (eVec (d+1) i-centerVec d)

theorem regularPoints_raw_sq (d : Nat) (r : ℝ) (hr : 0≤r) :
    rawVolume (regularPoints d r)^2 = (d+1:ℝ)*(r^2)^d := by
  unfold regularPoints
  rw [raw_smul _ _ hr,mul_pow,regular_raw_sq,←pow_mul,←pow_mul,Nat.mul_comm d 2,mul_comm]

theorem centeredPoints_raw_sq (d : Nat) (r : ℝ) (hr : 0≤r) :
    rawVolume (centeredPoints d r)^2 = (d+1:ℝ)*(r^2)^d := by
  unfold centeredPoints
  rw [raw_smul _ _ hr,raw_translate,mul_pow,regular_raw_sq,←pow_mul,←pow_mul,Nat.mul_comm d 2,mul_comm]

theorem regularPoints_dist_sq (d : Nat) (r : ℝ) (i j : Fin (d+1)) (hij : i≠j) :
    ‖regularPoints d r i-regularPoints d r j‖^2=2*r^2 := by
  unfold regularPoints
  rw [←smul_sub,norm_smul,mul_pow,eVec_dist_sq _ _ _ hij,Real.norm_eq_abs,sq_abs]
  ring

theorem centeredPoints_dist_sq (d : Nat) (r : ℝ) (i j : Fin (d+1)) (hij : i≠j) :
    ‖centeredPoints d r i-centeredPoints d r j‖^2=2*r^2 := by
  unfold centeredPoints
  rw [←smul_sub,show eVec (d+1) i-centerVec d-(eVec (d+1) j-centerVec d)=
    eVec (d+1) i-eVec (d+1) j by abel,norm_smul,mul_pow,eVec_dist_sq _ _ _ hij,Real.norm_eq_abs,sq_abs]
  ring

theorem centeredPoints_norm_sq (d : Nat) (r : ℝ) (i : Fin (d+1)) :
    ‖centeredPoints d r i‖^2=r^2*((d:ℝ)/(d+1:ℝ)) := by
  simp [centeredPoints,norm_smul,mul_pow,Real.norm_eq_abs,eVec_centered_norm_sq]

#print axioms regular_raw_sq
#print axioms centeredPoints_raw_sq
end BBN
