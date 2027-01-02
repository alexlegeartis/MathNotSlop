import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
open Filter Topology Real
namespace Dar
lemma index_scalar {f : ℝ → ℝ} {ρ : ℝ}
    (pot : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      (1/2:ℝ)*x^(ρ-ε) ≤ f (x^2)/f x ∧ f (x^2)/f x ≤ 2*x^(ρ+ε))
    (up : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, x*f (x^2)/f x ≤ C)
    (lo : ρ ≤ -1 → ∃ c : ℝ, 0<c ∧ ∀ᶠ x : ℝ in atTop, c ≤ x*f (x^2)/f x) :
    ρ = -1 := by
  obtain ⟨C,hu⟩ := up
  have h : ρ ≤ -1 := by
    by_contra! hr
    let ε := (1+ρ)/2
    have he : 0 < ε := by unfold ε; linarith
    have hp : 0 < 1+(ρ-ε) := by unfold ε; linarith
    obtain ⟨x,⟨hx,hh⟩,⟨hx',ht⟩⟩ := (((eventually_gt_atTop (0:ℝ)).and hu).and
      ((pot ε he).and ((tendsto_rpow_atTop hp).eventually (eventually_gt_atTop (2*C))))).exists
    change 2*C < x^(1+(ρ-ε)) at ht
    rw [Real.rpow_add hx, Real.rpow_one] at ht
    rw [mul_div_assoc] at hh
    linarith only [hh,ht,mul_le_mul_of_nonneg_left hx'.1 hx.le]
  refine le_antisymm h ?_
  by_contra! hr
  obtain ⟨c,hc,hd⟩ := lo h
  let ε := (-1-ρ)/2
  have he : 0 < ε := by unfold ε; linarith
  have hp : 0 < -(1+(ρ+ε)) := by unfold ε; linarith
  have tl := tendsto_rpow_neg_atTop hp
  rw [neg_neg] at tl
  obtain ⟨x,⟨hx,hh⟩,⟨hx',ht⟩⟩ := (((eventually_gt_atTop (0:ℝ)).and hd).and
    ((pot ε he).and (tl.eventually (gt_mem_nhds (half_pos hc))))).exists
  change x^(1+(ρ+ε)) < c/2 at ht
  rw [Real.rpow_add hx,Real.rpow_one] at ht
  rw [mul_div_assoc] at hh
  linarith only [hh,ht,mul_le_mul_of_nonneg_left hx'.2 hx.le]
end Dar
