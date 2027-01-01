import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Set Metric
namespace AK
noncomputable section
abbrev GridPoint (d : ℕ) := EuclideanSpace ℝ (Fin d)

lemma cover_grid (d : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    ∃ (K : ℕ) (z : Fin K → GridPoint d), (K:ℝ) ≤ 2^d*s^d ∧
      ∀ x : GridPoint d, (∀ i, 0 ≤ x i ∧ x i ≤ s) → ∃ j, dist x (z j) ≤ Real.sqrt d := by
  let k := ⌊s⌋₊ + 1
  let e := Fintype.equivFin (Fin d → Fin k)
  let z := fun j => (WithLp.toLp 2 (fun i => ((e.symm j i).val:ℝ)) : GridPoint d)
  refine ⟨_,z,?_,?_⟩
  · have hk : (k:ℝ) ≤ 2*s := by
      unfold k
      rw [Nat.cast_add,Nat.cast_one]
      linarith [Nat.floor_le (show 0 ≤ s by linarith)]
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hk _
  · intro x hx
    let u : Fin d → Fin k := fun i =>
      ⟨⌊x i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hx i).2)⟩
    refine ⟨e u,?_⟩
    rw [EuclideanSpace.dist_eq]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ _i : Fin d, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hz : z (e u) i = (⌊x i⌋₊:ℝ) := by
          change ((e.symm (e u) i).val:ℝ) = _
          rw [e.symm_apply_apply] <;> rfl
        rw [Real.dist_eq,hz,abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (hx i).1))]
        have hu : x i - (⌊x i⌋₊:ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one (x i)]
        simpa using pow_le_pow_left₀ (sub_nonneg.mpr (Nat.floor_le (hx i).1)) hu 2
      _ = _ := by simp

lemma pack_grid (d : ℕ) {s r : ℝ} (hr : 0 < r) (hs : 4*r ≤ s) :
    ∃ (K : ℕ) (z : Fin K → GridPoint d), (s/(6*r))^d ≤ (K:ℝ) ∧
      (∀ j, closedBall (z j) r ⊆ {x | ∀ i, 0 ≤ x i ∧ x i ≤ s}) ∧
      Pairwise (fun i j => Disjoint (closedBall (z i) r) (closedBall (z j) r)) := by
  let t := (s-2*r)/(3*r)
  have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  let k := ⌊t⌋₊ + 1
  let e := Fintype.equivFin (Fin d → Fin k)
  let z := fun j => (WithLp.toLp 2 (fun i => r+3*r*((e.symm j i).val:ℝ)) : GridPoint d)
  have near (j) (x : GridPoint d) (hx : x ∈ closedBall (z j) r) (i : Fin d) :
      3*r*((e.symm j i).val:ℝ) ≤ x i ∧ x i ≤ 2*r+3*r*((e.symm j i).val:ℝ) := by
    have hu := (PiLp.dist_apply_le x (z j) i).trans (mem_closedBall.mp hx)
    rw [Real.dist_eq,abs_le] at hu
    change -r ≤ x i - (r+3*r*((e.symm j i).val:ℝ)) ∧
      x i - (r+3*r*((e.symm j i).val:ℝ)) ≤ r at hu
    constructor <;> linarith
  refine ⟨_,z,?_,?_,?_⟩
  · have hk : s/(6*r) ≤ (k:ℝ) := by
      unfold k
      rw [Nat.cast_add,Nat.cast_one]
      apply le_trans _ (Nat.lt_floor_add_one t).le
      unfold t
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hs hr.le]
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
    exact pow_le_pow_left₀ (div_nonneg (by linarith) (by positivity)) hk _
  · intro j x hx i
    have hle : (e.symm j i).val ≤ ⌊t⌋₊ := Nat.le_of_lt_succ (e.symm j i).isLt
    have hb := (Nat.cast_le.mpr hle : ((e.symm j i).val:ℝ) ≤ (⌊t⌋₊:ℝ)).trans (Nat.floor_le ht)
    have hm := (le_div_iff₀ (by positivity : 0 < 3*r)).mp hb
    exact ⟨le_trans (by positivity) (near j x hx i).1, (near j x hx i).2.trans (by linarith)⟩
  · intro a b hab
    apply Set.disjoint_left.mpr
    intro x ha hb
    apply hab
    apply e.symm.injective
    funext i
    apply Fin.ext
    have aux (j l) (hj : x ∈ closedBall (z j) r) (hl : x ∈ closedBall (z l) r) :
        (e.symm j i).val ≤ (e.symm l i).val := by
      by_contra! h
      have hh : ((e.symm l i).val:ℝ)+1 ≤ ((e.symm j i).val:ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt h)
      linarith [(near j x hj i).1,(near l x hl i).2,mul_le_mul_of_nonneg_left hh
        (by positivity : 0 ≤ 3*r)]
    exact le_antisymm (aux a b ha hb) (aux b a hb ha)
end
end AK
