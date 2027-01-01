import Model
open Matrix Finset
namespace Tridiag
lemma pick_ext {N : ℕ} (x : Fin N → ℝ) (i : ℕ) (c : ℝ) :
    (∑ j : Fin N, (if j.val=i then c else 0)*x j) = c*extend x i := by
  by_cases hi : i < N
  · rw [sum_eq_single (⟨i,hi⟩ : Fin N)]
    · simp [extend, hi]
    · intro j _ hj
      rw [if_neg (show j.val ≠ i from fun h => hj (Fin.ext h)),zero_mul]
    · simp
  · rw [extend,dif_neg hi,mul_zero]
    apply sum_eq_zero
    intro j _
    rw [if_neg (by omega),zero_mul]

lemma row_action {N : ℕ} (a b : ℕ → ℝ) (x : Fin N → ℝ) (i : ℕ) (hi : i < N) :
    (∑ j : Fin N, normMatrix N a b ⟨i,hi⟩ j * x j) =
    extend x i - a i * extend x (i+1) - (if i=0 then 0 else b i * extend x (i-1)) := by
  simp_rw [normMatrix_apply,sub_mul,sum_sub_distrib]
  have e : (∑ j : Fin N, (if (⟨i,hi⟩ : Fin N)=j then (1:ℝ) else 0)*x j) = extend x i := by
    simp [ite_mul,extend,hi]
  rw [e, pick_ext]
  congr 1
  cases i with
  | zero => simp
  | succ i =>
    simpa [eq_comm] using pick_ext x i (b (i+1))

theorem weak_pivot {N : ℕ} {a b : ℕ → ℝ} (hdet : (normMatrix N a b).det ≠ 0)
    (hdom : ∀ i < N, |a i|+|b i| ≤ 1) (i : ℕ) (hi : i < N) :
    0 < pivot a b i := by
  suffices hh : 0 < pivot a b i ∧ |a i| ≤ pivot a b i from hh.1
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have bd : |a i| ≤ pivot a b i := by
      cases i with
      | zero => rw [pivot_zero]; linarith [hdom 0 hi, abs_nonneg (b 0)]
      | succ j =>
        obtain ⟨hp,ha⟩ := ih j (by omega) (by omega)
        have h : |a j*b (j+1)/pivot a b j| ≤ |b (j+1)| := by
          rw [abs_div,abs_mul,abs_of_pos hp,div_le_iff₀ hp,mul_comm (|b (j+1)|)]
          exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
        rw [pivot_succ]
        linarith [hdom (j+1) hi, (le_abs_self _).trans h]
    refine ⟨?_,bd⟩
    by_contra! h
    have hz : pivot a b i = 0 := le_antisymm h ((abs_nonneg _).trans bd)
    have ha : a i = 0 := abs_nonpos_iff.mp (bd.trans h)
    let A := normMatrix N a b
    let x : Fin N → ℝ := fun j => A⁻¹ j ⟨i,hi⟩
    have row (j : ℕ) (hj : j ≤ i) :
        extend x j - a j*extend x (j+1) - (if j=0 then 0 else b j*extend x (j-1)) =
          if j=i then 1 else 0 := by
      have hj' : j < N := by omega
      rw [← row_action a b x j hj']
      change (A * A⁻¹) ⟨j,hj'⟩ ⟨i,hi⟩ = _
      rw [Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet),Matrix.one_apply]
      simp [Fin.ext_iff]
    have elim (j : ℕ) (hj : j ≤ i) :
        pivot a b j*extend x j - a j*extend x (j+1) = if j=i then 1 else 0 := by
      induction j with
      | zero => simpa [pivot_zero] using row 0 hj
      | succ j prev =>
        have hp := (ih j (by omega) (by omega)).1
        have hprev := prev (by omega)
        rw [if_neg (by omega : j ≠ i)] at hprev
        have hx : extend x j = a j*extend x (j+1)/pivot a b j :=
          (eq_div_iff hp.ne').mpr (by linarith)
        have hr := row (j+1) hj
        rw [if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel, hx] at hr
        rw [pivot_succ,← hr]
        ring
    have bad := elim i le_rfl
    simp [ha,hz] at bad
end Tridiag
