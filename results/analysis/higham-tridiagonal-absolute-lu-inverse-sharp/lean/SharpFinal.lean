import Scaled
import SharpCol
import SharpDom
import Norm
open Matrix
open scoped Matrix
namespace Tridiag
noncomputable section

def sharpMatrix (N : ℕ) (s : ℝ) := normMatrix N (sharpA s) (sharpB s)
def sharpL (N : ℕ) (s : ℝ) := lower N (sharpA s) (sharpB s)
def sharpU (N : ℕ) (s : ℝ) := upper N (sharpA s) (sharpB s)

lemma sharp_pivots (N : ℕ) (s : ℝ) :
    ∀ i < N, pivot (sharpA s) (sharpB s) i ≠ 0 := by
  intro i _
  rw [sharp_pivot]
  split_ifs <;> positivity

lemma sharp_factor (N : ℕ) (s : ℝ) :
    sharpMatrix N s=sharpL N s*sharpU N s :=
  (factorLU (sharp_pivots N s)).symm

lemma sharp_det (N : ℕ) (s : ℝ) : (sharpMatrix N s).det ≠ 0 :=
  norm_det (sharp_pivots N s)

lemma strict_to_weak {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (h : StrictRowDominant A) : RowDominant A := fun i=>(h i).le

lemma sharp_weak {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (h1 : s ≤ 1) :
    RowDominant (sharpMatrix N s) := by
  intro i
  exact (normalMatrix_row_bound _ _ i).trans (by
    simp only [sharpMatrix,normMatrix,if_true,abs_one,sharpA,sharpB]
    by_cases h : i.val=0
    · have h' : i.val ≠ 1 := by omega
      simp [h,h',abs_of_nonneg hs,h1]
    · by_cases h' : i.val=1 <;> simp [h,h',abs_of_nonneg hs,h1])

lemma sharp_data {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : 0 ≤ s) (h1 : s ≤ 1) :
    let A:=sharpMatrix N s
    let L:=sharpL N s
    let U:=sharpU N s
    let z : Fin N := ⟨0,by omega⟩
    ‖fun i=>absM A⁻¹ i z‖=1/(1+s^2) ∧
    (absM U⁻¹*absM L⁻¹) z z=(1+2*s^2)/(1+s^2) := by
  let z : Fin N := ⟨0,by omega⟩
  let X:=uInv N (sharpA s) (sharpB s)
  let Y:=lInv N (sharpA s) (sharpB s)
  change ‖fun i=>absM (sharpMatrix N s)⁻¹ i z‖=1/(1+s^2) ∧
    (absM (sharpU N s)⁻¹*absM (sharpL N s)⁻¹) z z=_
  have hi : (sharpMatrix N s)⁻¹=X*Y := norm_inv_eq (sharp_pivots N s)
  have hu : (sharpU N s)⁻¹=X := upper_inv_eq (sharp_pivots N s)
  have hl : (sharpL N s)⁻¹=Y := lower_inv_eq N _ _
  rw [hi,hu,hl]
  have hP : 0 < 1/(1+s^2) := by positivity
  have H := sharp_pair hN hs
  change (X*Y) z z=1/(1+s^2) ∧
    (absM X*absM Y) z z=(1+2*s^2)/(1+s^2) at H
  refine ⟨le_antisymm ?_ ?_,H.2⟩
  · apply (pi_norm_le_iff_of_nonneg hP.le).mpr
    intro i
    simpa [Real.norm_eq_abs,absM] using sharp_col_signed hN hs h1 i
  · have hn := norm_le_pi_norm (fun i=>absM (X*Y) i z) z
    simpa [Real.norm_eq_abs,absM,H.1,abs_of_pos hP,abs_of_pos (show 0 < 1+s^2 by positivity)] using hn

lemma abs_factors_nonneg {N : ℕ} (U L : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    0 ≤ (absM U*absM L) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

lemma sharp_gap {N : ℕ} (hN : 2 ≤ N) {s c : ℝ} (hs : 0 ≤ s) (h1 : s ≤ 1)
    (hc : c < 1+2*s^2) :
    let A:=sharpMatrix N s
    let L:=sharpL N s
    let U:=sharpU N s
    let z : Fin N := ⟨0,by omega⟩
    c*‖fun i=>absM A⁻¹ i z‖ < ‖fun i=>(absM U⁻¹*absM L⁻¹) i z‖ := by
  let z : Fin N := ⟨0,by omega⟩
  let A:=sharpMatrix N s
  let L:=sharpL N s
  let U:=sharpU N s
  let H:=absM U⁻¹*absM L⁻¹
  change c*‖fun i=>absM A⁻¹ i z‖ < ‖fun i=>H i z‖
  have E := sharp_data hN hs h1
  change ‖fun i=>absM A⁻¹ i z‖=1/(1+s^2) ∧ H z z=(1+2*s^2)/(1+s^2) at E
  have HZ := norm_le_pi_norm (fun i=>H i z) z
  have hp : 0 < H z z := by rw [E.2]; positivity
  rw [E.1]
  calc
    _ < H z z := by
      rw [E.2,mul_one_div]
      exact div_lt_div_of_pos_right hc (by positivity)
    _ ≤ _ := by simpa [Real.norm_eq_abs,abs_of_pos hp] using HZ

/-- Sharpness in every dimension at least two, even under strict dominance
and strictly positive right hand sides. -/
theorem sharp_strict_rhs (N : ℕ) (hN : 2 ≤ N) {c : ℝ} (hc : c < 3) :
    ∃ (A L U : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ),
      A.det ≠ 0 ∧ IsTridiagonal A ∧ StrictRowDominant A ∧
      L.IsLowerTriangular ∧ U.IsUpperTriangular ∧ (∀ i,L i i=1) ∧ A=L*U ∧
      (∀ i,0 < y i) ∧ c*‖absM A⁻¹ *ᵥ y‖ < ‖(absM U⁻¹*absM L⁻¹)*ᵥ y‖ := by
  let d : ℝ := min (1/2) ((3-c)/8)
  let s : ℝ := 1-d
  have hd : 0 < d := lt_min (by norm_num) (by linarith)
  have hd1 : d ≤ 1/2 := min_le_left _ _
  have hd2 : d ≤ (3-c)/8 := min_le_right _ _
  have hs : 0≤s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hc' : c < 1+2*s^2 := by dsimp [s]; nlinarith [sq_nonneg d]
  let z : Fin N := ⟨0,by omega⟩
  obtain ⟨y,hy,hy'⟩ := positive_rhs z (sharp_gap hN hs hs1.le hc')
  refine ⟨sharpMatrix N s,sharpL N s,sharpU N s,y,sharp_det N s,
    norm_tridiagonal _ _ _,sharp_strict hs hs1,lower_triangular _ _ _,
    upper_triangular _ _ _,lower_diag _ _ _,sharp_factor _ _,hy,hy'⟩

/-- The factor 3 is attained with a coordinate vector in every dimension at least two. -/
theorem sharp_attained (N : ℕ) (hN : 2 ≤ N) :
    ∃ (A L U : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ),
      A.det ≠ 0 ∧ IsTridiagonal A ∧ RowDominant A ∧
      L.IsLowerTriangular ∧ U.IsUpperTriangular ∧ (∀ i,L i i=1) ∧ A=L*U ∧
      (∀ i,0 ≤ y i) ∧ 0 < ‖absM A⁻¹ *ᵥ y‖ ∧
      ‖(absM U⁻¹*absM L⁻¹)*ᵥ y‖=3*‖absM A⁻¹ *ᵥ y‖ := by
  let A:=sharpMatrix N 1
  let L:=sharpL N 1
  let U:=sharpU N 1
  let z : Fin N := ⟨0,by omega⟩
  let y (i : Fin N) : ℝ := if i=z then 1 else 0
  have hy : ∀ i,0 ≤ y i := by intro i; unfold y; split_ifs <;> norm_num
  have hey (B : Matrix (Fin N) (Fin N) ℝ) : B*ᵥ y=fun i=>B i z := by
    funext i
    simp [Matrix.mulVec,dotProduct,y,mul_ite]
  have hd : RowDominant A := sharp_weak (by norm_num) (by norm_num)
  have hn := sharp_det N 1
  have ht := norm_tridiagonal N (sharpA 1) (sharpB 1)
  have hL := lower_triangular N (sharpA 1) (sharpB 1)
  have hU := upper_triangular N (sharpA 1) (sharpB 1)
  have he := sharp_factor N 1
  have G := sharp_data hN (s:=1) (by norm_num) (by norm_num)
  change ‖fun i=>absM A⁻¹ i z‖=_ ∧ (absM U⁻¹*absM L⁻¹) z z=_ at G
  have up := norm_le_three (abs_factors_nonneg U⁻¹ L⁻¹)
    (fun i j => (entrywise_bound hd hn ht hL hU he i j).2) y hy
  refine ⟨A,L,U,y,hn,ht,hd,hL,hU,lower_diag _ _ _,he,hy,?_,le_antisymm up ?_⟩
  · rw [hey,G.1]; positivity
  · rw [hey,hey,G.1]
    have H := norm_le_pi_norm (fun i=>(absM U⁻¹*absM L⁻¹) i z) z
    rw [Real.norm_eq_abs,G.2] at H
    norm_num at H ⊢
    exact H

theorem dimension_one {A L U : Matrix (Fin 1) (Fin 1) ℝ} (h : A=L*U) :
    absM A⁻¹=absM U⁻¹*absM L⁻¹ := by
  ext i j
  have hi : i=(0:Fin 1) := Subsingleton.elim _ _
  have hj : j=(0:Fin 1) := Subsingleton.elim _ _
  subst i; subst j
  simp [absM,h,Matrix.mul_inv_rev,Matrix.mul_apply,Fin.sum_univ_one,abs_mul]

end
end Tridiag
