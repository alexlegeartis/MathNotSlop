import BirthBounds
open MeasureTheory Set Finset Filter
open scoped Topology
noncomputable section
namespace HJ
-- Exact one-sided consequence of the known continuous-time saturation
-- theorem, HJ §13.3 Eq.(13.85), Lemma 13.28 Eq.(13.87), in full-level
-- event form. The last fully born level is S(T_t).
def SatTimeLaw {m} (hm : 0<m) (μ : Measure (Sample m)) (v : ℝ) : Prop :=
  ∀ z : ℝ, 1/v<z →
    Tendsto (fun t : ℝ => μ.real {a | ∃ k : ℕ, z*t≤(k:ℝ) ∧ M hm k a≤t}) atTop (𝓝 0)

-- The inverse birth-time lower law follows from the saturation theorem,
-- with the direction of event inclusion and all thresholds checked.
lemma birth_from_saturation {m} (hm : 0<m) {μ : Measure (Sample m)} [IsProbabilityMeasure μ]
    {v : ℝ} (hv : 0<v) (H : SatTimeLaw hm μ v) :
    SaturationLaw hm μ v := by
  intro c hc hcv
  have Hrecip : 1/v<1/c := one_div_lt_one_div_of_lt hc hcv
  let z := (1/v+1/c)/2
  have hz : 1/v<z := by dsimp [z]; linarith
  have hz' : z<1/c := by dsimp [z]; linarith
  have hzc : z*c≤1 := (lt_div_iff₀ hc).mp hz' |>.le
  have HT := H z hz
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have Hε : 0<1-l := by linarith
    obtain ⟨T,hT⟩ := eventually_atTop.mp (HT.eventually (Iio_mem_nhds Hε))
    obtain ⟨K,hK⟩ := exists_nat_gt (T/c)
    have hK' := (div_lt_iff₀ hc).mp hK
    refine eventually_atTop.mpr ⟨K,fun k hk => ?_⟩
    have hkk : (K:ℝ)≤k := by exact_mod_cast hk
    have hTk : T≤c*(k:ℝ) := hK'.le.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hkk hc.le)
    let A := {a : Sample m | c*(k:ℝ)≤M hm k a}
    let B := {a : Sample m | ∃ j : ℕ, z*(c*(k:ℝ))≤(j:ℝ) ∧ M hm j a≤c*(k:ℝ)}
    have hA : MeasurableSet A := measurableSet_le measurable_const (M_meas hm k)
    have hsub : Aᶜ⊆B := by
      intro a ha
      have ha' : M hm k a < c*(k:ℝ) := lt_of_not_ge ha
      refine ⟨k,?_,ha'.le⟩
      rw [←mul_assoc]
      exact (mul_le_mul_of_nonneg_right hzc (show 0≤(k:ℝ) by positivity)).trans_eq (one_mul _)
    have hB := hT (c*(k:ℝ)) hTk
    change μ.real B<1-l at hB
    have H' := (measureReal_mono hsub (measure_ne_top μ _)).trans_lt hB
    have Hsum := measureReal_add_measureReal_compl (μ:=μ) hA
    simp at Hsum
    change l<μ.real A
    linarith
  · intro b hb
    exact Eventually.of_forall fun k =>
      (measureReal_mono (subset_univ _) (measure_ne_top μ _)).trans_lt (by simpa using hb)
end HJ
