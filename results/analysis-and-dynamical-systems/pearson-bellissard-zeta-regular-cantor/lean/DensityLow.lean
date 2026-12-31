import DensityHigh
open Set Filter Function MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal Topology BigOperators
namespace PB
noncomputable section
variable {C : Type*} [MetricSpace C] [MeasurableSpace C] [BorelSpace C]
variable (T : CylinderSystem C) (μ : Measure C) {s : ℝ}

def lowSet (s : ℝ) (A : Set C) (q : ℝ≥0∞) (n : ℕ) : Set C :=
    A∩{x | cut T μ s n x≤q}
theorem lowSet_measurable {A : Set C} (hA : MeasurableSet A) (q : ℝ≥0∞) (n : ℕ) :
    MeasurableSet (lowSet T μ s A q n) :=
  hA.inter (measurableSet_le (cut_measurable T μ s n) measurable_const)
theorem lowSet_mono (A : Set C) (q : ℝ≥0∞) : Monotone (lowSet T μ s A q) := by
  intro n m hnm x hx
  exact ⟨hx.1,(cut_anti T μ s x hnm).trans hx.2⟩

-- A point at which the cutoff densities remain finite cannot be an atom.
theorem low_point_atomzero (hs : 0<s) {q : ℝ≥0∞} (hqf : q<∞) {x : C} {n : ℕ}
    (hx : cut T μ s n x≤q) : μ {x}=0 := by
  have ht := (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hqf.ne hs).comp rho_zero
  have hb : ∀ᶠ m : ℕ in atTop, μ {x}≤q*(rho m)^s := by
    filter_upwards [eventually_ge_atTop n] with m hm
    obtain ⟨i,hi,hdiam⟩:=T.small x (rho m) (rho_pos m)
    have hden : density T μ s i≤q := (ratio_le_cut T μ s hi hdiam).trans ((cut_anti T μ s x hm).trans hx)
    have hle := low_cost_le T μ s hden
    exact (measure_mono (Set.singleton_subset_iff.mpr hi)).trans
      (hle.trans (show q*cost T s i≤q*(rho m)^s from by unfold cost; gcongr))
  exact le_antisymm (ge_of_tendsto ht hb) bot_le

-- Local mass bound for the restricted measure. If a set of small diameter
-- hits a uniformly controlled subset, its containing cylinder has no larger
-- diameter; the exceptional zero-diameter case is handled by atomlessness.
theorem low_restrict_bound (hs : 0<s) {A : Set C} (hA : MeasurableSet A)
    {q : ℝ≥0∞} (hqf : q<∞) (n : ℕ) {S : Set C} (hS : ediam S≤rho n) :
    μ.restrict (lowSet T μ s A q n) S≤q*(ediam S)^s := by
  let B:=lowSet T μ s A q n
  have hB : MeasurableSet B := lowSet_measurable T μ hA q n
  rw [Measure.restrict_apply' hB]
  by_cases hn : (S∩B).Nonempty
  · obtain ⟨x,hxS,hxB⟩:=hn
    have hc : cut T μ s n x≤q := hxB.2
    by_cases h0 : ediam S=0
    · have hss : S.Subsingleton := ediam_eq_zero_iff.mp h0
      have hsub : S∩B⊆({x}:Set C) := fun y hy=>Set.mem_singleton_iff.mpr (hss hy.1 hxS)
      have hh := (measure_mono hsub : μ (S∩B)≤μ {x})
      rw [low_point_atomzero T μ hs hqf hc] at hh
      exact hh.trans bot_le
    · obtain ⟨i,hi,hid⟩:=T.hull S (pos_iff_ne_zero.mpr h0)
      have hden := (ratio_le_cut T μ s (hi hxS) (hid.trans hS)).trans hc
      have hm := low_cost_le T μ s hden
      exact (measure_mono (Set.inter_subset_left.trans hi)).trans
        (hm.trans (show q*cost T s i≤q*(ediam S)^s from by unfold cost; gcongr))
  · rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty]
    exact bot_le

theorem low_subset_mass (hs : 0<s) {A : Set C} (hA : MeasurableSet A)
    {q : ℝ≥0∞} (hq : 0<q) (hqf : q<∞) (n : ℕ) :
    μ (lowSet T μ s A q n)≤q*(μH[s] : Measure C) A := by
  let B:=lowSet T μ s A q n
  have hB : MeasurableSet B := lowSet_measurable T μ hA q n
  have h : q⁻¹ • μ.restrict B ≤ (μH[s] : Measure C) := by
    apply le_hausdorffMeasure s _ (rho n) (rho_pos n)
    intro S hS
    rw [Measure.smul_apply,smul_eq_mul]
    have hh := low_restrict_bound T μ hs hA hqf n hS
    change μ.restrict B S≤q*(ediam S)^s at hh
    calc
      _ ≤ q⁻¹*(q*(ediam S)^s) := by gcongr
      _ = _ := by rw [←mul_assoc,ENNReal.inv_mul_cancel hq.ne' hqf.ne,one_mul]
  have hh := h B
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_self] at hh
  have hdiv : μ B/q≤(μH[s] : Measure C) B := by rw [div_eq_mul_inv,mul_comm]; exact hh
  have hm := (ENNReal.div_le_iff_le_mul (.inl hq.ne') (.inl hqf.ne)).mp hdiv
  rw [mul_comm] at hm
  exact hm.trans (show q*(μH[s] : Measure C) B≤q*(μH[s] : Measure C) A from by gcongr; exact Set.inter_subset_left)

-- Exact lower local comparison at small limsup density.
theorem low_comparison (hs : 0<s) {A : Set C} (hAm : MeasurableSet A)
    {q : ℝ≥0∞} (hq : 0<q) (hqf : q<∞) (hA : ∀ x∈A,L T μ s x<q) :
    μ A≤q*(μH[s] : Measure C) A := by
  have he : A=⋃ n,lowSet T μ s A q n := by
    ext x; constructor
    · intro hx
      obtain ⟨n,hn⟩:=low_has_cut T μ s (hA x hx)
      exact mem_iUnion.mpr ⟨n,hx,hn⟩
    · intro hx
      obtain ⟨n,hn⟩:=mem_iUnion.mp hx
      exact hn.1
  conv_lhs => rw [he,(lowSet_mono T μ A q).measure_iUnion]
  exact iSup_le (low_subset_mass T μ hs hAm hq hqf)

#print axioms low_point_atomzero
#print axioms low_restrict_bound
#print axioms low_comparison
end
end PB
