import BarrierDrawGrouped
import BarrierTemplateWeight
open scoped BigOperators
namespace OSP.Erdos413

theorem template_exact_weight_lower {J P : Type*} [Fintype J] [Fintype P]
    [DecidableEq J] (k : J → ℕ) (u v : P → ℝ)
    (hu : ∀ p, 0 ≤ u p) (hv : ∀ p, 0 < v p)
    (hR : 0 < ∑ p, u p / v p) :
    let w (p : P) := u p / v p
    let R := ∑ p, w p
    let K := ∑ j, k j
    let D := ∏ p, v p
    let F := ∏ j, ((k j).factorial : ℝ)
    D * (R ^ K * (1 - (K : ℝ)^2 * ((∑ p, w p ^ 2) / R^2)) / F) ≤
      ∑ t ∈ templates k,
        (∏ p ∈ occupied t, u p) * ∏ p ∈ vacant t, v p := by
  classical
  dsimp only
  let w (p : P) := u p / v p
  let F : ℝ := ∏ j, ((k j).factorial : ℝ)
  let D : ℝ := ∏ p, v p
  have hpF : 0 < F := Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos (k j))
  have hpD : 0 ≤ D := Finset.prod_nonneg fun p _ => (hv p).le
  have h := injective_draw_mass_unnormalized (I := Σ j, Fin (k j)) w hR
    (fun p => div_nonneg (hu p) (hv p).le)
  dsimp only at h
  rw [Fintype.card_sigma] at h
  simp only [Fintype.card_fin] at h
  have hGrouped : (∑ p, w p) ^ (∑ j, k j) *
      (1-((∑ j, k j : ℕ) : ℝ)^2 * ((∑ p, w p^2) / (∑ p, w p)^2)) ≤
      F * ∑ t ∈ templates k, ∏ p ∈ occupied t, w p := by
    refine h.trans_eq ?_
    unfold F
    rw [← draw_grouped_weight (P := P) (J := J) k w]
    apply Finset.sum_congr
    · ext a
      simp only [Finset.mem_univ]
    · intro a _
      by_cases ha : Function.Injective a
      · simp only [ha, if_true]
      · simp only [ha, if_false]
  have h' : ((∑ p, w p) ^ (∑ j, k j) *
      (1-((∑ j, k j : ℕ) : ℝ)^2 * ((∑ p, w p^2) / (∑ p, w p)^2))) / F ≤
      ∑ t ∈ templates k, ∏ p ∈ occupied t, w p :=
    (div_le_iff₀ hpF).2 (by simpa only [mul_comm F] using hGrouped)
  refine (mul_le_mul_of_nonneg_left h' hpD).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => (template_weight_factorization t u v
    (fun p => (hv p).ne')).symm

#print axioms template_exact_weight_lower
end OSP.Erdos413
