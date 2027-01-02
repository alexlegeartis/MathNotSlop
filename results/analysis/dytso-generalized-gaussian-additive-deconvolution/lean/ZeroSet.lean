import Analytic
import Tail
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.MetricSpace.ProperSpace
noncomputable section
open MeasureTheory Set Filter Topology
namespace DG

theorem F_continuous {p : ℝ} (hp : 2<p) : Continuous (F p 1) := by
  rw [← continuousOn_univ]
  exact (F_entire hp).continuousOn

theorem zeros_compact_finite {p : ℝ} (hp : 2<p) (K : Set ℂ) (hK : IsCompact K) :
    (K ∩ {z | F p 1 z=0}).Finite := by
  have hclosed : IsClosed {z : ℂ | F p 1 z=0} := isClosed_eq (F_continuous hp) continuous_const
  have hdisc : IsDiscrete {z : ℂ | F p 1 z=0} := by
    rw [isDiscrete_iff_nhdsNE]
    intro x hx
    rw [←disjoint_iff,disjoint_principal_right]
    exact nonzero_punctured hp x
  exact (hK.inter_right hclosed).finite (hdisc.mono inter_subset_right)

theorem all_real_finite (A : TailInput) {p : ℝ} (hp : 2<p) (he : ¬EvenOrder p)
    (hr : ∀ z : ℂ, F p 1 z=0 → z.im=0) :
    {z : ℂ | F p 1 z=0}.Finite := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (tail_eventually_nonzero A hp he)
  let R := max B 1
  apply (zeros_compact_finite hp (Metric.closedBall 0 R) (isCompact_closedBall _ _)).subset
  intro z hz
  refine ⟨?_,hz⟩
  have ee : z = (z.re:ℂ) := by apply Complex.ext <;> simp [hr z hz]
  have h1 : z.re < R := by
    by_contra! h
    exact hB z.re ((le_max_left B 1).trans h) (ee ▸ hz)
  have h2 : -z.re < R := by
    by_contra! h
    have hh : F p 1 ((-z.re:ℝ):ℂ)=0 := by
      rw [Complex.ofReal_neg,F_even,←ee]
      exact hz
    exact hB (-z.re) ((le_max_left B 1).trans h) hh
  rw [Metric.mem_closedBall,dist_zero_right,ee,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, h1.le⟩

end DG
