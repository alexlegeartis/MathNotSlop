import Base
noncomputable section
open scoped ENNReal NNReal
open Filter Set Finset Topology
namespace Sofi

def mulBlock (n : ℕ) (w : Fin (dim n) → ℝ) (z : HBlock n) : Block n :=
  WithLp.toLp (bp n) (fun j => w j * z j)

@[simp] theorem mulBlock_apply (n) (w) (z) (j) :
    mulBlock n w z j = w j * z j := rfl

theorem mulBlock_bound (n : ℕ) (w : Fin (dim n) → ℝ) (hw : ∀ j, 0 ≤ w j)
    (ht : ∑ j, w j ^ s n ≤ 1) (z : HBlock n) : ‖mulBlock n w z‖ ≤ ‖z‖ := by
  have hb : 0 < b n := by linarith [b_gt n]
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hb).mp
  rw [block_pow]
  simp only [mulBlock_apply,abs_mul,abs_of_nonneg (hw _)]
  have H := Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg
    (Finset.univ : Finset (Fin (dim n))) (s_triple n)
    (fun j _ => hw j) (fun j _ => abs_nonneg (z j))
  have A : (∑ j, w j ^ s n) ^ (b n / s n) ≤ 1 := by
    refine (Real.rpow_le_rpow (sum_nonneg (fun j _ => Real.rpow_nonneg (hw j) _)) ht (div_nonneg hb.le (s_pos n).le)).trans_eq ?_
    simp
  have B : (∑ j, |z j| ^ (2:ℝ)) ^ (b n / 2) = ‖z‖ ^ b n := by
    simp_rw [Real.rpow_two]
    rw [← hblock_sq, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    congr 1 <;> ring
  exact H.trans (by rw [B]; exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) A)

def blockOp (n : ℕ) (w : Fin (dim n) → ℝ) (hw : ∀ j, 0 ≤ w j)
    (ht : ∑ j, w j ^ s n ≤ 1) : HBlock n →L[ℝ] Block n :=
  LinearMap.mkContinuous
    {toFun := mulBlock n w
     map_add' := by
       intro x y
       apply PiLp.ext
       intro j
       simp [mul_add]
     map_smul' := by
       intro c x
       apply PiLp.ext
       intro j
       simp [mul_left_comm]} 1
    (fun z => by simpa using mulBlock_bound n w hw ht z)

@[simp] theorem blockOp_apply (n) (w) (hw) (ht) (z) (j) :
    blockOp n w hw ht z j = w j * z j := rfl

theorem blockOp_bound (n) (w) (hw) (ht) (z) :
    ‖blockOp n w hw ht z‖ ≤ ‖z‖ :=
  mulBlock_bound n w hw ht z

variable (w : ∀ n, Fin (dim n) → ℝ)
  (hw : ∀ n j, 0 ≤ w n j) (ht : ∀ n, ∑ j, w n j ^ s n ≤ 1)

def mulVec (z : H) : X :=
  mkTwo (fun n => blockOp n (w n) (hw n) (ht n) (z n)) (by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (lp_two_summable z)
    intro n
    gcongr
    exact blockOp_bound n (w n) (hw n) (ht n) (z n))

@[simp] theorem mulVec_apply (z : H) (n) (j) :
    mulVec w hw ht z n j = w n j * z n j := rfl

theorem mulVec_bound (z : H) : ‖mulVec w hw ht z‖ ≤ ‖z‖ := by
  have h : ‖mulVec w hw ht z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [lp_two_sq,lp_two_sq]
    refine Summable.tsum_le_tsum ?_ (lp_two_summable _) (lp_two_summable _)
    intro n
    change ‖blockOp n (w n) (hw n) (ht n) (z n)‖ ^ 2 ≤ ‖z n‖ ^ 2
    gcongr
    exact blockOp_bound n (w n) (hw n) (ht n) (z n)
  nlinarith [norm_nonneg (mulVec w hw ht z),norm_nonneg z]

def multiplier : H →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := mulVec w hw ht
      map_add' := by intro x y; apply lp.ext; funext n; apply PiLp.ext; intro j; simp [mul_add]
      map_smul' := by intro c x; apply lp.ext; funext n; apply PiLp.ext; intro j; simp [mul_left_comm] }
    1 (fun z => by simpa using mulVec_bound w hw ht z)

@[simp] theorem multiplier_apply (z : H) (n) (j) :
    multiplier w hw ht z n j = w n j * z n j := rfl

theorem multiplier_bound (z : H) : ‖multiplier w hw ht z‖ ≤ ‖z‖ :=
  mulVec_bound w hw ht z

end Sofi
