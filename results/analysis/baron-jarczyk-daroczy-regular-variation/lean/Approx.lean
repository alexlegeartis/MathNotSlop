import Period
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic
open Set
open scoped NNReal
namespace PeriodSupport
lemma approx_period {ψ : ℝ → ℝ} (hp : Function.Periodic ψ 1) (hc : Continuous ψ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ φ : ℝ → ℝ, ∃ L : ℝ≥0, Function.Periodic φ 1 ∧ LipschitzWith L φ ∧ ∀ s, |ψ s-φ s| ≤ ε := by
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp (period_uc hp hc) ε he
  obtain ⟨C,hC⟩ := (hp.compact_of_continuous one_ne_zero hc).exists_bound_of_continuousOn
    (continuous_id.continuousOn)
  have b (x : ℝ) : |ψ x| ≤ C := by simpa [Real.norm_eq_abs] using hC (ψ x) (mem_range_self x)
  have cn := (abs_nonneg _).trans (b 0)
  let L : ℝ≥0 := ⟨2*C/δ,by positivity⟩
  let F := fun x y : ℝ => ψ y + (L:ℝ)*|x-y|
  let φ := fun x => ⨅ y, F x y
  have low (x y : ℝ) : ψ x-ε ≤ F x y := by
    unfold F
    by_cases h : |x-y| < δ
    · have hh := hδ (show dist x y < δ from by rwa [Real.dist_eq])
      rw [Real.dist_eq] at hh
      linarith [(abs_lt.mp hh).2,mul_nonneg L.coe_nonneg (abs_nonneg (x-y))]
    · have hh := mul_le_mul_of_nonneg_left (not_lt.mp h) L.coe_nonneg
      rw [show (L:ℝ)*δ=2*C from div_mul_cancel₀ _ hd.ne'] at hh
      linarith [(abs_le.mp (b x)).2,(abs_le.mp (b y)).1]
  have bound (x) : BddBelow (range (F x)) := by
    refine ⟨ψ x-ε,?_⟩
    rintro _ ⟨y,rfl⟩; exact low x y
  have ub (x y : ℝ) : φ x ≤ F x y := ciInf_le (bound x) y
  have lip (x z : ℝ) : φ x - (L:ℝ)*|x-z| ≤ φ z := by
    refine le_ciInf fun y => ?_
    have hh := ub x y
    unfold F at hh ⊢
    linarith [mul_le_mul_of_nonneg_left (abs_sub_le x z y) L.coe_nonneg]
  refine ⟨φ,L,?_,LipschitzWith.of_dist_le_mul ?_,?_⟩
  · intro x
    apply le_antisymm
    · refine le_ciInf fun y => ?_
      have h := ub (x+1) (y+1)
      unfold F at h ⊢
      rwa [hp y,show x+1-(y+1)=x-y by ring] at h
    · refine le_ciInf fun y => ?_
      have e : ψ (y-1) = ψ y := by simpa using (hp (y-1)).symm
      have h := ub x (y-1)
      unfold F at h ⊢
      rwa [e,show x-(y-1)=x+1-y by ring] at h
  · intro x z
    rw [Real.dist_eq,Real.dist_eq,abs_le]
    have hr := lip z x
    rw [abs_sub_comm z x] at hr
    constructor <;> linarith [lip x z]
  · intro x
    have hx : φ x ≤ ψ x := by simpa [F] using ub x x
    have hl : ψ x-ε ≤ φ x := le_ciInf (low x)
    rw [abs_le]; constructor <;> linarith
end PeriodSupport
