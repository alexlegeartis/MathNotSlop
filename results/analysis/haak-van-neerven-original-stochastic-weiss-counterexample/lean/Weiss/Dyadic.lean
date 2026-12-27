module

public import Weiss.Compact

/-!
# Vanishing at both ends, but no dyadic square summability
The 2013 criterion randomizes entire dyadic operators as vectors of HS.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped lp InnerProductSpace

namespace Weiss

lemma entry_limit {F : Filter Right}
    (h : Tendsto (fun z : Right => ‖z.val‖) F (𝓝 0) ∨
      Tendsto (fun z : Right => ‖z.val‖) F atTop) (x : H) (i : ℕ) :
    Tendsto (fun z => scaled z x i) F (𝓝 0) := by
  have ht : Tendsto (fun z => ‖scaled z x i‖^2) F (𝓝 0) := by
    simp only [scaled_sq]
    have ha := a_pos i
    have hp (z : Right) : 0 ≤ ‖z.val‖ * x i ^ 2 / ‖z.val + (a i : ℂ)‖ ^ 2 := by positivity
    rcases h with h|h
    · have h0 : Tendsto (fun z : Right => ‖z.val‖ * x i ^ 2 / a i ^ 2) F (𝓝 0) := by
        simpa using (h.mul_const (x i ^ 2)).div_const (a i ^ 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hp ?_
      intro z
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [den_bound z i, sq_nonneg ‖z.val‖])
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h.const_div_atTop (x i ^ 2)) hp ?_
      intro z
      rw [div_le_div_iff₀ (sq_pos_of_pos (den_pos z i)) (s_pos z)]
      nlinarith only [mul_le_mul_of_nonneg_left (show ‖z.val‖^2 ≤ ‖z.val + (a i : ℂ)‖^2
        by linarith [den_bound z i, sq_nonneg (a i)]) (sq_nonneg (x i))]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Real.sqrt_sq] using ht.sqrt

theorem ends {F : Filter Right}
    (h : Tendsto (fun z : Right => ‖z.val‖) F (𝓝 0) ∨
      Tendsto (fun z : Right => ‖z.val‖) F atTop) : Tendsto columns F (𝓝 0) := by
  refine compact_HS.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun z => subset_closure ⟨z, rfl⟩) ?_
  intro v _ hv
  ext j i
  let ev : HS →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i).comp
    (lp.evalCLM ℂ (fun _ : ℕ => HC) 2 j)
  have hc := hv.continuousAt_comp (f := ev) ev.continuous.continuousAt
  have ht : Tendsto (ev ∘ columns) F (𝓝 0) := by
    change Tendsto (fun z => columns z j i) F (𝓝 0)
    simp only [columns_apply]
    exact entry_limit h (B (unitVec ℝ j)) i
  exact eq_of_nhds_neBot (ClusterPt.mono hc ht)

def dyadic (k : ℤ) : Right :=
  ⟨((2 : ℝ) ^ k : ℝ), by exact Complex.ofReal_ne_zero.mpr (by positivity),
    by rw [Complex.ofReal_re]; positivity⟩

lemma dyadic_at (i : ℕ) : (dyadic (-((i : ℤ)+1))).val = (a i : ℂ) := by
  simp [dyadic, a, zpow_neg, zpow_add₀, div_eq_mul_inv]

lemma dyadic_lower (i : ℕ) :
    b 0 ^ 2 / 4 / ((i : ℝ)+1) ≤ ‖columns (dyadic (-((i : ℤ)+1)))‖ ^ 2 := by
  let z := dyadic (-((i : ℤ)+1))
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _)
    (lp.norm_apply_le_norm (by norm_num) (columns z) 0) 2)
  rw [columns_apply]
  refine le_trans ?_ (coord_bound _ i)
  change _ ≤ ‖scaled z (B (unitVec ℝ 0)) i‖ ^ 2
  have ha := a_pos i
  rw [scaled_sq, show z.val = _ from dyadic_at i, ← Complex.ofReal_add, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg (by positivity)]
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos (b_pos _) (b_pos _)).le (B_entry_le 0 i) 2) ha.le) (sq_nonneg _))
  rw [mul_pow, b_sq i]
  apply le_of_eq
  field_simp
  ring

theorem dyadic_fails : ¬ Summable (fun k : ℤ => ‖columns (dyadic k)‖ ^ 2) := by
  intro hs
  apply harmonic (b 0 ^ 2 / 4) (by have := b_pos 0; positivity)
  have hinj : Function.Injective (fun i : ℕ => -((i : ℤ)+1)) := by
    intro i j h
    dsimp at h
    omega
  exact Summable.of_nonneg_of_le (fun _ => by positivity) dyadic_lower (hs.comp_injective hinj)

theorem dyadic_gaussian_fails {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℤ → Ω → ℝ}
    (h : ∀ k, StdNormal (X k) P) (ind : iIndepFun X P) :
    ¬ Summable (fun k => times (h k) (columns (dyadic k))) :=
  fun hs => dyadic_fails ((gaussian_series_iff h ind _).mp hs)

end Weiss
