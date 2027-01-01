import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open Matrix
open scoped Matrix BigOperators
namespace Tridiag
noncomputable section

def pair (a b:ℕ→ℝ) (i:ℕ) : ℝ := a i*b (i+1)
def leftRet (a b:ℕ→ℝ) : ℕ→ℝ
  | 0 => 0
  | i+1 => pair a b i/(1-leftRet a b i)
def pivot (a b:ℕ→ℝ) (i:ℕ) : ℝ := 1-leftRet a b i

lemma pivot_zero (a b:ℕ→ℝ) : pivot a b 0=1 := by simp [pivot,leftRet]
lemma pivot_succ (a b:ℕ→ℝ) (i:ℕ) :
    pivot a b (i+1)=1-a i*b (i+1)/pivot a b i := rfl

def normMatrix (N:ℕ) (a b:ℕ→ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j=>if i=j then 1 else if j.val=i.val+1 then -a i.val
    else if i.val=j.val+1 then -b i.val else 0

def extend {N:ℕ} (x:Fin N→ℝ) (i:ℕ) : ℝ := if h:i<N then x ⟨i,h⟩ else 0

lemma normMatrix_apply {N:ℕ} (a b:ℕ→ℝ) (i j:Fin N) :
    normMatrix N a b i j=(if i=j then 1 else 0)-
      (if j.val=i.val+1 then a i.val else 0)-
      (if i.val=j.val+1 then b i.val else 0) := by
  by_cases h:i=j
  · subst j; simp [normMatrix]
  · by_cases h1:j.val=i.val+1
    · have h2 : ¬ i.val=j.val+1 := by omega
      simp only [normMatrix,if_neg h,if_pos h1,if_neg h2,zero_sub,sub_zero]
    · by_cases h2:i.val=j.val+1
      · simp only [normMatrix,if_neg h,if_neg h1,if_pos h2,zero_sub,sub_zero]
      · simp only [normMatrix,if_neg h,if_neg h1,if_neg h2,sub_zero]

def RowDominant {N:ℕ} (A:Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j|≤|A i i|
def StrictRowDominant {N:ℕ} (A:Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i|
def IsTridiagonal {N:ℕ} (A:Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i j, i≠j → j.val≠i.val+1 → i.val≠j.val+1 → A i j=0

def absM {N:ℕ} (A:Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j=>|A i j|

lemma strict_left {a b:ℕ→ℝ} (hd:∀ i,|a i|+|b i|<1) (i:ℕ) :
    |leftRet a b i|≤|b i| := by
  induction i with
  | zero => simp [leftRet]
  | succ i ih =>
    have hp : 0<1-leftRet a b i := by
      have E: leftRet a b i≤|b i| := (le_abs_self _).trans ih
      have h := hd i
      linarith [abs_nonneg (a i)]
    have hb : |a i|≤1-leftRet a b i := by
      have E: leftRet a b i≤|b i| := (le_abs_self _).trans ih
      linarith [hd i]
    rw [leftRet,pair,abs_div,abs_mul,abs_of_pos hp,div_le_iff₀ hp]
    simpa [mul_comm (1-leftRet a b i)] using mul_le_mul_of_nonneg_right hb (abs_nonneg (b (i+1)))

lemma strict_pivot {a b:ℕ→ℝ} (hd:∀ i,|a i|+|b i|<1) (i:ℕ) :
    0<pivot a b i := by
  unfold pivot
  have E: leftRet a b i≤|b i| := (le_abs_self _).trans (strict_left hd i)
  linarith [hd i,abs_nonneg (a i)]

end
end Tridiag
