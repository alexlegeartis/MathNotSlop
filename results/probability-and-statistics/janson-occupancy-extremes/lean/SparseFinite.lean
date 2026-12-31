import Bounds
open scoped BigOperators
open Finset Function
namespace Janson
noncomputable section

theorem finite_at_bound {n M d : ℕ} (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (h0 : 0<w 0)
    (hd : 0<d) (hpd : 0<w d) (hn : M<n) {G R C : ℝ} (hG : 1≤G) (hR : 1≤R) (hC : 0≤C)
    (hgrowth : ∀ k,w k≤C*G^k*w 0)
    (hrep : ∀ r : Fin d, (M:ℝ)*w 0≤((n:ℝ)-(M:ℝ))*w (representative w d r))
    (hstep : (M:ℝ)*w 0≤((G*R)^d)⁻¹*((n:ℝ)-(M:ℝ))*w d)
    (i : Fin n) (k : Fin (M+1)) :
    atW w n M M i k ≤ (C*(G*R)^(repBound w d)/R^k.val)*Z w n M M := by
  let B := G*R
  have B1 : 1≤B := one_le_mul_of_one_le_of_one_le hG hR
  have B0 : 0<B := lt_of_lt_of_le zero_lt_one B1
  have G0 : 0<G := lt_of_lt_of_le zero_lt_one hG
  have R0 : 0<R := lt_of_lt_of_le zero_lt_one hR
  have hrhs : 0≤(C*B^(repBound w d)/R^k.val)*Z w n M M :=
    mul_nonneg (div_nonneg (mul_nonneg hC (pow_nonneg B0.le _)) (pow_nonneg R0.le _)) (Z_nonneg w hw _ _ _)
  by_cases hk : w k.val=0
  · rw [atW_zeroWeight w i k hk]
    exact hrhs
  have hpk : 0<w k.val := lt_of_le_of_ne (hw _) (Ne.symm hk)
  obtain ⟨r,q,hkq⟩ := rep_decomposition w d k.val hd hpk
  let a := representative w d r
  let s := M-k.val
  have hks : k.val≤M := Nat.le_of_lt_succ k.isLt
  have haM : a≤k.val := by change k.val=a+d*q at hkq; omega
  have hs : s+a+d*q=M := by change k.val=a+d*q at hkq; dsimp [s]; omega
  have hrepStep : Z w n M s≤Z w n M (s+a) := by
    by_cases ha : a=0
    · simp [ha]
    · have hp : 0<a := Nat.pos_of_ne_zero ha
      have H := step_bound w hw hn hp (rep_pos w d r h0) (show s+a≤M by omega) (b:=1) (by simpa [a] using hrep r)
      simpa using H
  have hiter := repeat_step w hw hn hd hpd (show s+a+d*q≤M by omega)
    (inv_nonneg.mpr (pow_nonneg B0.le d)) (b:=(B^d)⁻¹) hstep
  rw [hs] at hiter
  have hZ : Z w n M s≤(B^a/B^k.val)*Z w n M M := by
    calc
      _ ≤ Z w n M (s+a) := hrepStep
      _ ≤ _ := hiter
      _ = _ := by
        congr 1
        rw [inv_pow,← pow_mul,hkq,pow_add]
        change (B^(d*q))⁻¹=B^a/(B^a*B^(d*q))
        field_simp
  have hAt : atW w n M M i k ≤ (C*G^k.val)*Z w n M s := by
    apply (mul_le_mul_iff_right₀ h0).mp
    calc
      w 0*atW w n M M i k = atW w n M M i k*w 0 := by ring
      _ ≤ Z w n M s*w k.val := atW_remove i k hks w hw
      _ ≤ Z w n M s*(C*G^k.val*w 0) := mul_le_mul_of_nonneg_left (hgrowth _) (Z_nonneg w hw _ _ _)
      _ = _ := by ring
  calc
    _ ≤ _ := hAt
    _ ≤ (C*G^k.val)*((B^a/B^k.val)*Z w n M M) := mul_le_mul_of_nonneg_left hZ (mul_nonneg hC (pow_nonneg G0.le _))
    _ = (C*B^a/R^k.val)*Z w n M M := by
      dsimp [B]
      rw [mul_pow]
      field_simp
      rw [mul_pow]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Z_nonneg w hw _ _ _)
      apply div_le_div_of_nonneg_right _ (pow_nonneg R0.le _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ B1 (rep_le w d r)) hC

def maxW (w : ℕ→ℝ) (n M K : ℕ) : ℝ :=
  ∑ x ∈ (rows n M M).filter (fun x => ∃ i : Fin n, K≤(x i).val), wt w x

def maxProb (w : ℕ→ℝ) (n M K : ℕ) : ℝ := maxW w n M K / Z w n M M

theorem maxW_nonneg (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (n M K : ℕ) : 0≤maxW w n M K :=
  sum_nonneg (fun _ _ => wt_nonneg w hw _)

theorem maxW_union (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (n M K : ℕ) :
    maxW w n M K ≤ ∑ i : Fin n, ∑ k : Fin (M+1), if K≤k.val then atW w n M M i k else 0 := by
  classical
  unfold maxW atW
  rw [sum_filter]
  have E (i : Fin n) (k : Fin (M+1)) :
      (if K≤k.val then ∑ x ∈ (rows n M M).filter (fun x => x i=k), wt w x else 0) =
      ∑ x ∈ rows n M M, if K≤k.val ∧ x i=k then wt w x else 0 := by
    rw [sum_filter]
    by_cases h : K≤k.val
    · simp [h]
    · simp [h]
  simp_rw [E]
  conv_rhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  rw [sum_comm]
  by_cases H : ∃ i : Fin n, K≤(x i).val
  · rw [if_pos H]
    obtain ⟨i,hi⟩ := H
    calc
      wt w x = (if K≤(x i).val ∧ x i=x i then wt w x else 0) := by simp [hi]
      _ ≤ ∑ j : Fin n, if K≤(x i).val ∧ x j=x i then wt w x else 0 :=
        single_le_sum (f:=fun j : Fin n => if K≤(x i).val ∧ x j=x i then wt w x else 0)
          (by intro j hj; split_ifs; exact wt_nonneg w hw _; rfl) (mem_univ i)
      _ ≤ _ := single_le_sum (f:=fun k : Fin (M+1) => ∑ j : Fin n, if K≤k.val ∧ x j=k then wt w x else 0)
        (by intro k hk; apply sum_nonneg; intro j hj; split_ifs; exact wt_nonneg w hw _; rfl) (mem_univ (x i))
  · rw [if_neg H]
    apply sum_nonneg
    intro k hk
    apply sum_nonneg
    intro j hj
    split_ifs
    · exact wt_nonneg w hw _
    · rfl

theorem finite_max_bound {n M d K : ℕ} (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (h0 : 0<w 0)
    (hd : 0<d) (hpd : 0<w d) (hn : M<n) {G R C : ℝ} (hG : 1≤G) (hR : 1≤R) (hC : 0≤C)
    (hgrowth : ∀ k,w k≤C*G^k*w 0)
    (hrep : ∀ r : Fin d, (M:ℝ)*w 0≤((n:ℝ)-(M:ℝ))*w (representative w d r))
    (hstep : (M:ℝ)*w 0≤((G*R)^d)⁻¹*((n:ℝ)-(M:ℝ))*w d)
    (hZ : 0<Z w n M M) :
    maxProb w n M K ≤ (n:ℝ)*(M+1)*(C*(G*R)^(repBound w d)/R^K) := by
  have R0 : 0<R := lt_of_lt_of_le zero_lt_one hR
  have C0 : 0≤C*(G*R)^(repBound w d) := mul_nonneg hC (pow_nonneg (mul_nonneg (by linarith) R0.le) _)
  unfold maxProb
  apply (div_le_iff₀ hZ).mpr
  calc
    _ ≤ _ := maxW_union w hw n M K
    _ ≤ ∑ i : Fin n, ∑ k : Fin (M+1), (C*(G*R)^(repBound w d)/R^K)*Z w n M M := by
      apply sum_le_sum; intro i hi
      apply sum_le_sum; intro k hk
      split_ifs with h
      · apply le_trans (finite_at_bound w hw h0 hd hpd hn hG hR hC hgrowth hrep hstep i k)
        apply mul_le_mul_of_nonneg_right _ hZ.le
        exact div_le_div_of_nonneg_left C0 (pow_pos R0 _) (pow_le_pow_right₀ hR h)
      · exact mul_nonneg (div_nonneg C0 (pow_nonneg R0.le _)) hZ.le
    _ = _ := by simp [nsmul_eq_mul]; ring
end
end Janson

