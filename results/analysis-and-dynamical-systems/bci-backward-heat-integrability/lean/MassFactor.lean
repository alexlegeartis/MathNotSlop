import GaussianPower
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
theorem memLp_iff_powerMass {X : Type} [TopologicalSpace X] [MeasureSpace X] [BorelSpace X]
    {f : X→ℝ} (hf : Continuous f) {p : ℝ} (hp : 0 < p) :
    MemLp f (ENNReal.ofReal p) volume ↔ powerMass p f < ∞ := by
  unfold MemLp powerMass
  rw [and_iff_right hf.aestronglyMeasurable,
    eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp [hp]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  simp_rw [Real.enorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
theorem powerMass_tensor {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasureSpace X] [MeasureSpace Y] [BorelSpace X] [BorelSpace Y]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    {f : X→ℝ} {h : Y→ℝ} (hf : Continuous f) (hh : Continuous h) (p : ℝ) :
    powerMass p (fun x : X×Y => f x.1*h x.2) = powerMass p f * powerMass p h := by
  unfold powerMass
  change (∫⁻ x : X×Y, ENNReal.ofReal (|f x.1*h x.2|^p)
      ∂((volume:Measure X).prod (volume:Measure Y))) = _
  have heq : (fun x : X×Y => ENNReal.ofReal (|f x.1*h x.2|^p)) =
      fun x => ENNReal.ofReal (|f x.1|^p)*ENNReal.ofReal (|h x.2|^p) := by
    funext x
    rw [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
  rw [heq]
  have hfm : AEMeasurable (fun x => ENNReal.ofReal (|f x|^p)) (volume : Measure X) := by
    exact (by fun_prop : Measurable (fun x => ENNReal.ofReal (|f x|^p))).aemeasurable
  have hhm : AEMeasurable (fun x => ENNReal.ofReal (|h x|^p)) (volume : Measure Y) := by
    exact (by fun_prop : Measurable (fun x => ENNReal.ofReal (|h x|^p))).aemeasurable
  exact lintegral_prod_mul hfm hhm
theorem Lp_tensor_iff (d : ℕ) {f : ℝ→ℝ} (hf : Continuous f) {p t : ℝ}
    (hp : 0 < p) (ht : 0 < t) :
    MemLp (fun x : ℝ×(Fin d→ℝ) => f x.1*phi d t x.2) (ENNReal.ofReal p) volume ↔ LP p f := by
  have hh := phi_continuous d t
  have hprod : Continuous (fun x : ℝ×(Fin d→ℝ) => f x.1*phi d t x.2) :=
    (hf.comp continuous_fst).mul (hh.comp continuous_snd)
  unfold LP
  rw [memLp_iff_powerMass hprod hp, memLp_iff_powerMass hf hp, powerMass_tensor hf hh]
  have hφ0 := (phi_power_mass_pos d ht hp).ne'
  have hφf := phi_power_mass_finite d ht hp
  exact ⟨fun h => ENNReal.lt_top_of_mul_ne_top_left h.ne hφ0, fun h => ENNReal.mul_lt_top h hφf⟩
theorem heatD_Lp_iff (gauss : GaussianCosIntegral) (d : ℕ) (β b : ℝ)
    {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    MemLp (heatD d t (extend d (g β b))) (ENNReal.ofReal p) volume ↔ LP p (heat t (g β b)) := by
  have hcont : Continuous (heat t (g β b)) := by
    rw [heat_sum gauss β b ht]
    exact continuous_U β b t ht.le
  rw [show heatD d t (extend d (g β b)) =
    fun x => heat t (g β b) x.1*phi d t x.2 by funext x; exact heatD_tensor gauss d ht _ x]
  exact Lp_tensor_iff d hcont hp ht
end
end BCI
