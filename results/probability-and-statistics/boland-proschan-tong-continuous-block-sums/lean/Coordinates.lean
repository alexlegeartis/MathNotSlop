import Fiber
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory Matrix
open scoped BigOperators
noncomputable section
namespace BlockSums

def mat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,1,0,0;0,0,1,1;1/2,-1/2,0,0;0,0,1/2,-1/2]

theorem mat_det : mat.det = -1 := by
  have hm0 : mat.submatrix Fin.succ (0:Fin 4).succAbove =
      (!![0,1,1;-1/2,0,0;0,1/2,-1/2] : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hm1 : mat.submatrix Fin.succ (1:Fin 4).succAbove =
      (!![0,1,1;1/2,0,0;0,1/2,-1/2] : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hd0 : (mat.submatrix Fin.succ (0:Fin 4).succAbove).det = (-1/2:ℝ) := by
    rw [hm0,Matrix.det_fin_three]
    change (0:ℝ)*0*(-1/2)-0*0*(1/2)-1*(-1/2)*(-1/2)+1*0*0+
      1*(-1/2)*(1/2)-1*0*0 = -1/2
    norm_num
  have hd1 : (mat.submatrix Fin.succ (1:Fin 4).succAbove).det = (1/2:ℝ) := by
    rw [hm1,Matrix.det_fin_three]
    change (0:ℝ)*0*(-1/2)-0*0*(1/2)-1*(1/2)*(-1/2)+1*0*0+
      1*(1/2)*(1/2)-1*0*0 = 1/2
    norm_num
  have h0 : mat 0 0=1 := rfl
  have h1 : mat 0 1=1 := rfl
  have h2 : mat 0 2=0 := rfl
  have h3 : mat 0 3=0 := rfl
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four,h0,h1,h2,h3,hd0,hd1]
  norm_num

def split4 : V 4 ≃ᵐ V 2 × V 2 :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ⊕ Fin 2 => ℝ)
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))

theorem split4_preserving : MeasurePreserving split4 volume volume := by
  exact (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin 2 ⊕ Fin 2 => ℝ)
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm)

theorem split4_left (x : V 4) (i : Fin 2) :
    (split4 x).1 i = x (Fin.castAdd 2 i) := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ⊕ Fin 2 => ℝ) e.symm) x (.inl i) = _
  have H := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β:=fun _ => ℝ) x (e (.inl i))
  rw [e.symm_apply_apply] at H
  exact H
theorem split4_right (x : V 4) (i : Fin 2) :
    (split4 x).2 i = x (Fin.natAdd 2 i) := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ⊕ Fin 2 => ℝ) e.symm) x (.inr i) = _
  have H := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β:=fun _ => ℝ) x (e (.inr i))
  rw [e.symm_apply_apply] at H
  exact H

def encode (x : V 4) : V 2 × V 2 :=
  (block x, ![(x 0-x 1)/2,(x 2-x 3)/2])

theorem encode_eq (x : V 4) : encode x = split4 (Matrix.toLin' mat x) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [encode,block,split4_left,Matrix.toLin'_apply,
      dotProduct,mat,Fin.sum_univ_succ]
  · ext i
    fin_cases i <;> simp [encode,split4_right,Matrix.toLin'_apply,
      dotProduct,mat,Fin.sum_univ_succ] <;> ring

def decode (p : V 2 × V 2) : V 4 := coord p.1 p.2

theorem decode_encode (x : V 4) : decode (encode x)=x := by
  ext i
  fin_cases i <;> simp [decode,encode,coord,block] <;> ring

theorem encode_decode (x : V 2 × V 2) : encode (decode x)=x := by
  apply Prod.ext
  · exact coord_block _ _
  · ext i; fin_cases i <;> simp [encode,decode,coord]

theorem encode_preserving : MeasurePreserving encode volume volume := by
  have H : MeasurePreserving (Matrix.toLin' mat) volume volume := by
    refine ⟨(LinearMap.continuous_on_pi _).measurable,?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [mat_det]; norm_num),mat_det]
    norm_num
  have H' := split4_preserving.comp H
  exact (show encode = split4 ∘ Matrix.toLin' mat from funext encode_eq) ▸ H' -- oriented below

theorem decode_meas : Measurable decode := by
  unfold decode coord
  fun_prop

theorem decode_preserving : MeasurePreserving decode volume volume := by
  refine ⟨decode_meas,?_⟩
  calc
    Measure.map decode volume = Measure.map decode (Measure.map encode volume) := by
      rw [encode_preserving.map_eq]
    _ = Measure.map (decode ∘ encode) volume := Measure.map_map decode_meas encode_preserving.measurable
    _ = volume := by
      have H : decode ∘ encode = id := funext decode_encode
      rw [H,Measure.map_id]

theorem block_decode (x : V 2 × V 2) : block (decode x)=x.1 := coord_block _ _

theorem block_meas : Measurable block := by
  have H : block = Prod.fst ∘ encode := rfl
  rw [H]
  exact measurable_fst.comp encode_preserving.measurable
end BlockSums
