module

public import Variation

@[expose] public section

/-! Differentiation in the uniform tensor norm. For a normed space of tensor
fields, evaluation on a velocity X is a continuous linear functional of norm
at most g₀(X,X) in the g₀-relative sup norm. -/
noncomputable section
open Set Filter Topology
namespace Katz
variable {m d : ℕ} {G : Model m d}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Only the equation at the initial time is needed. The expansion is deduced
from differentiation in norm, including its uniformity in all lifted curves. -/
theorem tensor_variation (eval : State m d → B →L[ℝ] ℝ) (g : ℝ → B) (ric : B)
    (h0 : ∀ (c : Lift G) s, s ∈ Icc (0 : ℝ) 1 → eval (c.state s) (g 0) = c.speedSq s)
    (hR : ∀ (c : Lift G) s, s ∈ Icc (0 : ℝ) 1 → eval (c.state s) ric = c.ric s)
    (hbound : ∀ (c : Lift G) s, s ∈ Icc (0 : ℝ) 1 → ‖eval (c.state s)‖ ≤ c.speedSq s)
    (hc : ∀ (c : Lift G) (u : B), ContinuousOn (fun s ↦ eval (c.state s) u) (Icc 0 1))
    (hd : HasDerivWithinAt g ((-2 : ℝ) • ric) (Ioi 0) 0) :
    InitialVariation G (fun t x ↦ eval x (g t)) := by
  refine ⟨h0, Eventually.of_forall fun t c ↦ hc c (g t), ?_⟩
  let D := (-2 : ℝ) • ric
  have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd
  refine ⟨fun t ↦ ‖slope g 0 t - D‖, ?_, ?_⟩
  · simpa [D] using (ht.sub_const D).norm
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have tp : 0 < t := ht
    intro c s hs
    have h := (eval (c.state s)).le_opNorm (slope g 0 t - D)
    have e : eval (c.state s) (g t) - (c.speedSq s - 2*t*c.ric s) =
        t * eval (c.state s) (slope g 0 t - D) := by
      rw [slope_def_module, sub_zero, map_sub, map_smul, map_sub, h0 c s hs]
      simp only [D, map_smul, hR c s hs, smul_eq_mul]
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos tp, abs_of_nonneg (norm_nonneg _), mul_assoc, mul_comm ‖_‖]
    refine mul_le_mul_of_nonneg_left ?_ tp.le
    rw [← Real.norm_eq_abs]
    exact h.trans (mul_le_mul_of_nonneg_right (hbound c s hs) (norm_nonneg _))

theorem tensor_derivative (eval : State m d → B →L[ℝ] ℝ) (g : ℝ → B) (ric : B)
    (h0 : ∀ (c : Lift G) s, s ∈ Icc (0 : ℝ) 1 → eval (c.state s) (g 0) = c.speedSq s)
    (hR : ∀ (c : Lift G) s, s ∈ Icc (0 : ℝ) 1 → eval (c.state s) ric = c.ric s)
    (hbound : ∀ (c : Lift G) s, s ∈ Icc (0 : ℝ) 1 → ‖eval (c.state s)‖ ≤ c.speedSq s)
    (hc : ∀ (c : Lift G) (u : B), ContinuousOn (fun s ↦ eval (c.state s) u) (Icc 0 1))
    (hd : HasDerivWithinAt g ((-2 : ℝ) • ric) (Ioi 0) 0) :
    HasDerivWithinAt (fun t ↦ least (G := G) (energy (fun x ↦ eval x (g t))))
      (-4 * ∑ j, G.θ j ^ 2) (Ioi 0) 0 :=
  variation_derivative (tensor_variation eval g ric h0 hR hbound hc hd)

end Katz
