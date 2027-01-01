import Moment

open Finset Nat
open scoped BigOperators
namespace ErdosShift

noncomputable def polyGeo (s a : ℕ) : ℝ := ((a+2:ℕ):ℝ)^s * (1/2:ℝ)^a

theorem polyGeo_nonneg (s a : ℕ) : 0 ≤ polyGeo s a := by
  unfold polyGeo
  positivity

theorem polyGeo_summable (s : ℕ) : Summable (polyGeo s) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) s (r := (1/2:ℝ)) (by norm_num)
  have h' := (summable_nat_add_iff 2).2 h
  have h'' := h'.mul_left 4
  have he : polyGeo s = (fun i : ℕ => 4 * (↑(i + 2) ^ s * (1 / 2 : ℝ) ^ (i + 2))) := by
    funext a
    unfold polyGeo
    rw [pow_add]
    norm_num
    ring
  rw [he]
  exact h''


noncomputable def C (s : ℕ) : ℝ := ∑' a, polyGeo s a

theorem C_nonneg (s : ℕ) : 0 ≤ C s := tsum_nonneg (polyGeo_nonneg s)

theorem local_weight_bound (s B p : ℕ) (hp : 2 ≤ p) :
    (∑ a : Fin B, w s a / (p:ℝ)^(a:ℕ)) ≤ 1 + C s / (p:ℝ)^2 := by
  have hp0 : 0 < (p:ℝ) := by positivity
  have hpinv : (p:ℝ)⁻¹ ≤ 1/2 := by
    rw [← one_div, div_le_iff₀ hp0]
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => w s a / (p:ℝ)^a)]
  cases B with
  | zero => simp; have := C_nonneg s; positivity
  | succ B =>
    cases B with
    | zero => simp [w]; have := C_nonneg s; positivity
    | succ B =>
      rw [show B+1+1 = 2+B by omega, Finset.sum_range_add]
      norm_num [Finset.sum_range_succ,w_zero,w_one]
      calc
        (∑ a ∈ range B, w s (2+a) / (p:ℝ)^(2+a)) ≤
          ∑ a ∈ range B, polyGeo s a / (p:ℝ)^2 := by
          apply Finset.sum_le_sum
          intro a ha
          unfold polyGeo
          have h : w s (2+a) ≤ ((a+2:ℕ):ℝ)^s := by
            simpa [Nat.add_comm] using w_le_pow s (2+a) (by omega)
          have h' : (p:ℝ)⁻¹ ^ a ≤ (1/2:ℝ)^a := pow_le_pow_left₀ (by positivity) hpinv _
          have he := mul_le_mul h h' (by positivity) (show 0 ≤ (((a+2:ℕ):ℝ)^s) by positivity)
          rw [pow_add]
          rw [inv_pow] at he
          calc
            _ = (w s (2+a) * ((p:ℝ)^a)⁻¹) / (p:ℝ)^2 := by ring
            _ ≤ _ := div_le_div_of_nonneg_right he (by positivity)
        _ = (∑ a ∈ range B, polyGeo s a) / (p:ℝ)^2 := by rw [Finset.sum_div]
        _ ≤ _ := div_le_div_of_nonneg_right
          ((polyGeo_summable s).sum_le_tsum _ (fun a _ => polyGeo_nonneg s a)) (by positivity)


noncomputable def S2 : ℝ := ∑' n : ℕ, (n:ℝ)⁻¹ ^ 2
theorem S2_summable : Summable (fun n : ℕ => (n:ℝ)⁻¹ ^ 2) := by
  simp_rw [inv_pow]
  exact Real.summable_nat_pow_inv.mpr (by decide)
theorem S2_nonneg : 0 ≤ S2 := tsum_nonneg fun _ => by positivity

noncomputable def boundC (s : ℕ) : ℝ := Real.exp (C s * S2)
theorem boundC_pos (s : ℕ) : 0 < boundC s := Real.exp_pos _

theorem finite_prime_bound (S : Finset ℕ) (hp : ∀ p ∈ S, 2 ≤ p) (s B : ℕ) :
    (∏ p ∈ S, ∑ a : Fin B, w s a / (p:ℝ)^(a:ℕ)) ≤ boundC s := by
  calc
    _ ≤ ∏ p ∈ S, Real.exp (C s / (p:ℝ)^2) := by
      apply Finset.prod_le_prod
      · intro p h
        exact Finset.sum_nonneg fun a _ => div_nonneg (w_nonneg _ _) (by positivity)
      · intro p h
        exact (local_weight_bound s B p (hp p h)).trans (Real.add_one_le_exp _ |> fun h => by linarith)
    _ = Real.exp (∑ p ∈ S, C s / (p:ℝ)^2) := by rw [Real.exp_sum]
    _ ≤ boundC s := by
      unfold boundC
      apply Real.exp_le_exp.mpr
      simp_rw [div_eq_mul_inv, ← inv_pow, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (C_nonneg s)
      exact S2_summable.sum_le_tsum _ (fun p _ => by positivity)

theorem uniform_moment (s X : ℕ) :
    ∑ n ∈ range X, (d0 (n+1):ℝ)^s ≤ (X:ℝ)*boundC s := by
  classical
  let S := (range (X+2)).filter Nat.Prime
  let p : S → ℕ := fun a => a.val
  have hp (i : S) : (p i).Prime := (Finset.mem_filter.mp i.property).2
  have hS (i : ℕ) (hi : i ∈ S) : 2 ≤ i := ((Finset.mem_filter.mp hi).2).two_le
  have hsub {n : ℕ} (hn : n ∈ range X) : (n+1).primeFactors ⊆ S := by
    have hn' := Finset.mem_range.mp hn
    intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := Nat.le_of_dvd (by omega : 0<n+1) (Nat.dvd_of_mem_primeFactors hq); omega,
      Nat.prime_of_mem_primeFactors hq⟩
  have heq : ∑ n ∈ range X, (d0 (n+1):ℝ)^s = ∑ n ∈ range X, W s p (X+2) (n+1) := by
    apply Finset.sum_congr rfl
    intro n hn
    symm
    exact W_is_weight (by omega) (fun q hq => (Finset.mem_filter.mp hq).2) (hsub hn)
      (fun q hq => (Nat.factorization_lt q (by omega : n+1 ≠ 0)).trans (by have := Finset.mem_range.mp hn; omega)) s
  rw [heq]
  apply (mean_W_bound p hp Subtype.val_injective s (X+2) X).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.prod_coe_sort (s := S) (f := fun p : ℕ => ∑ a : Fin (X+2), w s a / (p:ℝ)^(a:ℕ))]
  exact finite_prime_bound S hS s (X+2)

#print axioms uniform_moment
end ErdosShift
