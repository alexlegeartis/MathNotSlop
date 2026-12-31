import Statement
open MeasureTheory Set Finset Filter
open scoped ENNReal NNReal Topology BigOperators
namespace Kolyada
noncomputable section

/-- The measured seminorm uses the literal Lebesgue integral of |g|^p. -/
theorem intervalNorm_integral {p : ℝ} (hp : 0 < p) (g : ℝ → ℝ) (a b : ℝ) :
    intervalNorm p g a b = (∫⁻ x in Icc a b, ENNReal.ofReal (|g x|^p))^(1/p) := by
  unfold intervalNorm L
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  congr 1
  apply lintegral_congr
  intro x
  rw [Real.enorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

def criticalSeminorm (p : ℝ) (g : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ (_ : 0<t ∧ t≤1/(order p:ℝ)),
    omega p (order p) g t / ENNReal.ofReal (t^(1+1/p))

/-- The pointwise modulus inequality is exactly boundedness of the theta=infinity seminorm. -/
theorem seminorm_equivalent {p : ℝ} (hp : 1 ≤ p) (g : ℝ → ℝ) :
    CriticalMod p g ↔ Measurable g ∧ intervalNorm p g 0 1 + criticalSeminorm p g < ∞ := by
  constructor
  · rintro ⟨hg,hLp,C,hC,h⟩
    refine ⟨hg,ENNReal.add_lt_top.2 ⟨hLp,?_⟩⟩
    refine lt_of_le_of_lt (b:=ENNReal.ofReal C) ?_ ENNReal.ofReal_lt_top
    show criticalSeminorm p g ≤ ENNReal.ofReal C
    unfold criticalSeminorm
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    have Hpos : 0 < t^(1+1/p) := Real.rpow_pos_of_pos ht.1 _
    apply (ENNReal.div_le_iff (by simpa using Hpos) ENNReal.ofReal_ne_top).2
    rw [← ENNReal.ofReal_mul hC]
    exact h t ht.1 ht.2
  · rintro ⟨hg,hb⟩
    obtain ⟨hLp,hS⟩ := ENNReal.add_lt_top.1 hb
    refine ⟨hg,hLp,(criticalSeminorm p g).toReal,ENNReal.toReal_nonneg,?_⟩
    intro t ht1 ht2
    have Hpos : 0 < t^(1+1/p) := Real.rpow_pos_of_pos ht1 _
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hS.ne]
    apply (ENNReal.div_le_iff (by simpa using Hpos) ENNReal.ofReal_ne_top).1
    unfold criticalSeminorm
    exact le_iSup_of_le t (le_iSup_of_le ⟨ht1,ht2⟩ le_rfl)

/-- Exact finiteness of the usual (extended-real) norm, simultaneously for every finite p≥1. -/
theorem simultaneous_norm_counterexample :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x ∈ Icc (0:ℝ) 1, 0 < g x) ∧
      ∀ p : ℝ, 1 ≤ p →
       intervalNorm p g 0 1+criticalSeminorm p g < ∞ ∧
       ¬ (intervalNorm p (rearr g) 0 1+criticalSeminorm p (rearr g) < ∞) := by
  refine ⟨f,f_cont,fun x _ => f_pos x,?_⟩
  intro p hp
  have H := (critical_equiv_mod hp f).1 (f_critical hp)
  exact ⟨((seminorm_equivalent hp f).1 H).2,fun h =>
    rearr_not_critical hp ((critical_equiv_mod hp (rearr f)).2
      ((seminorm_equivalent hp (rearr f)).2 ⟨rearr_measurable,h⟩))⟩
end
end Kolyada
