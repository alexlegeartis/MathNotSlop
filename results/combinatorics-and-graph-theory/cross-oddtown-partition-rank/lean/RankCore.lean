import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators
open Matrix
namespace CrossOddtown

variable {F : Type*} [Field F]

def entryPow {a b : Type*} (A : Matrix a b F) (s : ℕ) : Matrix a b F :=
  fun i j => A i j ^ s

theorem rank_entryPow_factor {a b c : Type*} [Fintype c] [Fintype b]
    (U : Matrix a c F) (V : Matrix c b F) (s : ℕ) :
    (entryPow (U * V) s).rank ≤ Fintype.card c ^ s := by
  classical
  let U' : Matrix a (Fin s → c) F := fun i t => ∏ h, U i (t h)
  let V' : Matrix (Fin s → c) b F := fun t j => ∏ h, V (t h) j
  have he : entryPow (U * V) s = U' * V' := by
    ext i j
    change (∑ t, U i t * V t j)^s = ∑ t : Fin s → c, (∏ h, U i (t h)) * ∏ h, V (t h) j
    rw [Fintype.sum_pow]
    simp only [Finset.prod_mul_distrib]
  rw [he]
  exact (Matrix.rank_mul_le_left U' V').trans (by simpa using Matrix.rank_le_card_width U')

theorem rank_factorization {a b : Type*} [Fintype a] [Fintype b]
    (A : Matrix a b F) :
    ∃ (U : Matrix a (Fin A.rank) F) (V : Matrix (Fin A.rank) b F), A = U * V := by
  classical
  let S := LinearMap.range A.mulVecLin
  let B : Module.Basis (Fin A.rank) F S := Module.finBasis F S
  let colS (j : b) : S := ⟨A.col j, by
    change A.col j ∈ LinearMap.range A.mulVecLin
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j,rfl⟩⟩
  let U : Matrix a (Fin A.rank) F := fun i t => (B t : a → F) i
  let V : Matrix (Fin A.rank) b F := fun t j => B.repr (colS j) t
  refine ⟨U, V, ?_⟩
  ext i j
  have he := B.sum_repr (colS j)
  have he' := congrArg (fun z : S => (z : a → F) i) he
  change (colS j : a → F) i = ∑ t, (B t : a → F) i * B.repr (colS j) t
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at he'
  rw [← he']
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem rank_entryPow {a b : Type*} [Fintype a] [Fintype b]
    (A : Matrix a b F) (s : ℕ) : (entryPow A s).rank ≤ A.rank ^ s := by
  obtain ⟨U,V,h⟩ := rank_factorization A
  calc
    (entryPow A s).rank = (entryPow (U * V) s).rank := by rw [← h]
    _ ≤ A.rank ^ s := by simpa using rank_entryPow_factor U V s

def delta {b : Type*} [DecidableEq b] (x y : b) : F := if x = y then 1 else 0
def diff {L : ℕ} (y : Fin L) (z : Fin (L+1)) : F :=
  delta y.succ z - delta 0 z

theorem sum_diff {L : ℕ} (y : Fin L) :
    ∑ z : Fin (L+1), (diff y z : F) = 0 := by
  classical
  simp [diff, delta, Finset.sum_sub_distrib]

theorem sum_diff_delta {L : ℕ} (x y : Fin L) :
    ∑ z : Fin (L+1), (delta x.succ z : F) * diff y z = delta x y := by
  classical
  simp [diff, delta, Fin.succ_inj, eq_comm (a := (0 : Fin (L+1))), eq_comm (a := y)]

theorem sum_diff_neq {L : ℕ} (x y : Fin L) :
    ∑ z : Fin (L+1), (1 - (delta x.succ z : F)) * diff y z = -delta x y := by
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, sum_diff, sum_diff_delta, zero_sub]

def differenceMatrix (r L : ℕ) : Matrix (Fin r → Fin (L+1)) (Fin r → Fin L) F :=
  fun z y => ∏ h, diff (y h) (z h)

def neqMatrix (r L : ℕ) : Matrix (Fin r → Fin (L+1)) (Fin r → Fin (L+1)) F :=
  fun x y => ∏ h, (1 - delta (x h) (y h))

theorem neqMatrix_apply (r L : ℕ) (x y : Fin r → Fin (L+1)) :
    neqMatrix r L x y = (if ∀ h, x h ≠ y h then 1 else 0 : F) := by
  classical
  by_cases h : ∀ h, x h ≠ y h
  · simp [neqMatrix, delta, h]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    rw [if_neg (by exact fun H => H i hi)]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [delta,hi])

theorem prod_delta_eq {r L : ℕ} (x y : Fin r → Fin L) :
    (∏ h, (delta (x h) (y h) : F)) = (1 : Matrix (Fin r → Fin L) (Fin r → Fin L) F) x y := by
  classical
  by_cases h : x = y
  · subst y
    simp [delta]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [delta,hi])

theorem neq_rank_lower (r L : ℕ) :
    L ^ r ≤ (neqMatrix r L : Matrix _ _ F).rank := by
  classical
  let A := (neqMatrix r L : Matrix _ _ F).submatrix (fun x : Fin r → Fin L => fun h => (x h).succ) id
  let D : Matrix (Fin r → Fin (L+1)) (Fin r → Fin L) F := differenceMatrix r L
  have he : A * D = ((-1 : F) ^ r) • (1 : Matrix (Fin r → Fin L) (Fin r → Fin L) F) := by
    ext x y
    change (∑ z : Fin r → Fin (L+1),
      (∏ h, (1 - (delta (x h).succ (z h) : F))) * ∏ h, diff (y h) (z h)) =
        (-1 : F)^r * (1 : Matrix (Fin r → Fin L) (Fin r → Fin L) F) x y
    rw [← prod_delta_eq]
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (ι := Fin r) (κ := fun _ => Fin (L+1))
      (fun h z => (1 - (delta (x h).succ z : F)) * diff (y h) z)]
    simp only [sum_diff_neq]
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have hs : (-1 : F)^r ∈ nonZeroDivisors F := mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  calc
    L^r = (A * D).rank := by rw [he, Matrix.rank_smul_of_mem_nonZeroDivisors _ hs, Matrix.rank_one]; simp
    _ ≤ A.rank := Matrix.rank_mul_le_left _ _
    _ ≤ (neqMatrix r L : Matrix _ _ F).rank := Matrix.rank_submatrix_le _ _ _

end CrossOddtown

