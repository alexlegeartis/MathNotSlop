import PathAbove
import Cutoff
import RejectLaw
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace SP
noncomputable section
lemma consistency (hS : SpacingInput) (P : Measure ℝ) [IsProbabilityMeasure P]
    (hC : Continuous (cdf P)) (hBad : badCDF P) {w : ℝ→ℝ} (hw : Continuous w)
    (hpw : ∀ u ∈ Ioo (0:ℝ) 1, 0 < w u) {c : ℕ→ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (rejection P (weightOf w) c) atTop (𝓝 1) := by
  obtain ⟨a,b,z,hab,hbz,ha,hGap⟩ := hBad
  obtain ⟨h1,h2⟩ := witness_levels hab hbz ha hGap
  obtain ⟨r1,r2,r3,hr1,hr1a,hr2,hr23,hr3,hg⟩ :=
    strict_fractions ha h1 h2 (t := (b-a)/(z-a)) hGap
  let q := qfun P hC
  obtain ⟨d,hd,hpath⟩ := path_above (fun u hu => qinv P hC hu) (qstrict P hC) hw hpw
    hab hbz hr1 hr1a hr2 hr23 hr3 hg
  have H : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, c n < D q (weightOf w) n ω := by
    filter_upwards [eval_pos,law_slln] with ω hp hl
    filter_upwards [hpath ω hp hl, hc.eventually (gt_mem_nhds hd)] with n hn hc'
    exact hc'.trans hn
  have Z := Cut.prob_limit μ (A := univ) (B:=fun n => {ω : Ω | c n < D q (weightOf w) n ω})
    MeasurableSet.univ (fun n => measurableSet_lt measurable_const (D_meas (qmeas P hC) _ n))
    (H.mono fun ω h _ => h)
  have J : Tendsto (fun n => Cut.tail μ (D q (weightOf w) n) (c n)) atTop (𝓝 1) := by
    simpa [Cut.tail] using Z
  convert J using 1
  funext n
  symm
  exact D_tail hS q (qmeas P hC) (qstrict P hC).monotoneOn P (qlaw P hC) _ n _
end
end SP
