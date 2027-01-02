import Mathlib.Probability.BorelCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace CFR
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
lemma ae_avoid (E:ℕ→Set Ω) (b:ℕ→ℝ) (hb:Summable b)
    (h:∀ᶠ j in atTop, μ.real (E j)≤b j) :
    ∀ᵐ ω ∂μ, ∀ᶠ j in atTop,ω∉E j := by
  apply MeasureTheory.ae_eventually_notMem
  have H : Summable (fun j=>μ.real (E j)) := by
    apply Summable.of_norm_bounded_eventually_nat hb
    filter_upwards [h] with j hj
    simpa [Real.norm_eq_abs,abs_of_nonneg (measureReal_nonneg (μ:=μ) (s:=E j))] using hj
  have E' : (fun j=>ENNReal.ofReal (μ.real (E j)))=(fun j=>μ (E j)) := funext fun _=>ofReal_measureReal
  rw [←E']; exact H.tsum_ofReal_ne_top
lemma ae_hit (E:ℕ→Set Ω) (hE:∀ j,MeasurableSet (E j)) (hi:iIndepSet E μ)
    (c:ℝ) (hc:0<c) (h:∀ᶠ j in atTop,c≤μ.real (E j)) :
    ∀ᵐ ω ∂μ, ∃ᶠ j in atTop,ω∈E j := by
  have div : ∑' j, μ (E j)=∞ := by
    by_contra hn
    have H := ENNReal.summable_toReal hn
    have ht := H.tendsto_atTop_zero
    have hu : ∀ᶠ j in atTop,(μ (E j)).toReal<c := ht.eventually_lt_const hc
    obtain ⟨j,hj,hj'⟩ := (h.and hu).exists
    exact (not_lt_of_ge hj) hj'
  have M:=ProbabilityTheory.measure_limsup_eq_one hE hi div
  have Z : μ ((Filter.limsup E atTop)ᶜ)=0 := by
    rw [measure_compl (MeasurableSet.measurableSet_limsup hE) (measure_ne_top μ _),M,measure_univ,tsub_self]
  have H : ∀ᵐ ω ∂μ,ω∈Filter.limsup E atTop := ae_iff.mpr Z
  filter_upwards [H] with ω hw
  exact mem_limsup_iff_frequently_mem.mp hw
lemma ae_sum_zero (f:ℕ→Ω→ℝ) (hf:∀ j,Measurable (f j))
    (hi:∀ j,Integrable (f j) μ) (hn:∀ j ω,0≤f j ω)
    (b:ℕ→ℝ) (hb:Summable b) (h:∀ᶠ j in atTop,(∫ ω,f j ω ∂μ)≤b j) :
    ∀ᵐ ω ∂μ, Tendsto (fun j=>f j ω) atTop (𝓝 0) := by
  have H : Summable (fun j=>∫ ω,f j ω ∂μ) := by
    apply Summable.of_norm_bounded_eventually_nat hb
    filter_upwards [h] with j hj
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (hn j))]
    exact hj
  have M (j:ℕ) : ∫⁻ ω,ENNReal.ofReal (f j ω) ∂μ=ENNReal.ofReal (∫ ω,f j ω ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hi j) (ae_of_all _ (hn j))).symm
  have E : ∫⁻ ω,∑' j,ENNReal.ofReal (f j ω) ∂μ<∞ := by
    rw [lintegral_tsum (f:=fun j ω=>ENNReal.ofReal (f j ω)) (fun j=>(ENNReal.measurable_ofReal.comp (hf j)).aemeasurable)]
    simp_rw [M]
    exact H.tsum_ofReal_lt_top
  have Ha : ∀ᵐ ω ∂μ,∑' j,ENNReal.ofReal (f j ω)<∞ :=
    ae_lt_top (Measurable.ennreal_tsum (f:=fun j ω=>ENNReal.ofReal (f j ω)) (fun j=>ENNReal.measurable_ofReal.comp (hf j))) E.ne
  filter_upwards [Ha] with ω hω
  have G := ENNReal.summable_toReal hω.ne
  have E' : (fun j=>(ENNReal.ofReal (f j ω)).toReal)=fun j=>f j ω := funext fun j=>ENNReal.toReal_ofReal (hn j ω)
  rw [E'] at G
  exact G.tendsto_atTop_zero
end CFR
