import LpParts
import Mathlib.Topology.Order.Monotone

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Steinwart
noncomputable section
variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
variable (q : ℝ≥0∞) [Fact (1 ≤ q)]

theorem part_nonneg (z : Lp ℝ q ν) : 0 ≤ part ν q z := le_sup_right

theorem norm_mono_nonneg {z w : Lp ℝ q ν} (hz : 0 ≤ z) (hzw : z ≤ w) :
    ‖z‖ ≤ ‖w‖ := by
  apply norm_le_norm_of_abs_le_abs
  rw [abs_of_nonneg hz,abs_of_nonneg (hz.trans hzw)]
  exact hzw

theorem part_smul (c : ℝ) (hc : 0 ≤ c) (z : Lp ℝ q ν) :
    part ν q (c • z) = c • part ν q z := by
  apply Lp.ext
  filter_upwards [part_ae ν q (c • z),Lp.coeFn_smul c z,
    Lp.coeFn_smul c (part ν q z),part_ae ν q z] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃]
  change max (c*z x) 0 = c * part ν q z x
  rw [h₄,mul_max_of_nonneg _ _ hc,mul_zero]

omit [Fact (1 ≤ q)] in
theorem norm_max_parts (z : Lp ℝ ∞ ν) :
    ‖z‖ = max ‖part ν ∞ z‖ ‖part ν ∞ (-z)‖ := by
  apply le_antisymm
  · have hbound : ∀ᵐ x ∂ν, ‖z x‖ ≤ max ‖part ν ∞ z‖ ‖part ν ∞ (-z)‖ := by
      filter_upwards [Example.ae_norm_Linf (part ν ∞ z),Example.ae_norm_Linf (part ν ∞ (-z)),
        part_ae ν ∞ z,part_ae ν ∞ (-z),Lp.coeFn_neg z] with x h₁ h₂ h₃ h₄ h₅
      rw [h₃,Real.norm_of_nonneg (le_max_right _ _)] at h₁
      rw [h₄,h₅,Real.norm_of_nonneg (le_max_right _ _)] at h₂
      rw [Real.norm_eq_abs,abs_le]
      constructor
      · change max (-z x) 0 ≤ ‖part ν ∞ (-z)‖ at h₂
        have hn : -z x ≤ max ‖part ν ∞ z‖ ‖part ν ∞ (-z)‖ := (le_max_left (-z x) 0).trans (h₂.trans (le_max_right _ _))
        linarith
      · exact (le_max_left (z x) 0).trans (h₁.trans (le_max_left _ _))
    simpa using Lp.norm_le_of_ae_bound (show 0 ≤ max ‖part ν ∞ z‖ ‖part ν ∞ (-z)‖ by positivity) hbound
  · have hp : ∀ᵐ x ∂ν, ‖part ν ∞ z x‖ ≤ ‖z‖ := by
      filter_upwards [part_ae ν ∞ z,Example.ae_norm_Linf z] with x hx hy
      rw [hx,Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans hy) (norm_nonneg _)
    have hn : ∀ᵐ x ∂ν, ‖part ν ∞ (-z) x‖ ≤ ‖z‖ := by
      filter_upwards [part_ae ν ∞ (-z),Example.ae_norm_Linf z,Lp.coeFn_neg z] with x hx hy hz
      rw [hx,hz,Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le ((neg_le_abs _).trans hy) (norm_nonneg _)
    exact max_le (by simpa using Lp.norm_le_of_ae_bound (norm_nonneg z) hp)
      (by simpa using Lp.norm_le_of_ae_bound (norm_nonneg z) hn)

namespace Family
variable (D : Family (Lp ℝ 1 ν)) (P : Duality ν 1 ∞) (m aplus : Lp ℝ 1 ν)
variable (hB : D.B = Densities ν 1)
variable (hm : m ∈ D.B) (hp : aplus ∈ D.B)
variable (hlo : ∀ r ∈ D.J, D.G m < r) (hhi : ∀ r ∈ D.J, r < D.G aplus)

omit [Fact (1 ≤ q)] in
include hm hp hlo hhi in
theorem endpoint_formula (r : ℝ) (hr : r ∈ D.J) :
    ‖D.K m r‖ = max ‖Pos ν 1 ∞ D P m r‖ (D.gamma m aplus r * ‖Neg ν 1 ∞ D P aplus r‖) := by
  have heq : D.K m r = D.gamma m aplus r • D.L aplus r := by
    ext x; exact D.K_eq m aplus hm hp hlo hhi r hr x
  have hk : k ν 1 ∞ D P m r = D.gamma m aplus r • ell ν 1 ∞ D P aplus r := by
    unfold k ell
    rw [heq,map_smul]
  have hnorm : ‖k ν 1 ∞ D P m r‖ = ‖D.K m r‖ := P.iso.symm.norm_map _
  have hg := (D.gamma_pos m aplus hm hp hlo hhi r hr).le
  rw [← hnorm,norm_max_parts ν]
  change max ‖Pos ν 1 ∞ D P m r‖ ‖part ν ∞ (-k ν 1 ∞ D P m r)‖ = _
  rw [hk,← smul_neg,part_smul ν ∞ _ hg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hg]
  rfl

omit [Fact (1 ≤ q)] in
include P hB hm hp hlo hhi in
theorem exceptional_norm_countable :
    Set.Countable {r ∈ D.J | ¬ ContinuousWithinAt (fun s => ‖D.K m s‖) D.J r} := by
  have hP : AntitoneOn (fun r => ‖Pos ν 1 ∞ D P m r‖) D.J := by
    intro r hr s hs hrs
    exact norm_mono_nonneg ν ∞ (part_nonneg ν ∞ _) (Pos_anti ν 1 ∞ D P m hB hm hlo hr hs hrs)
  have hN : MonotoneOn (fun r => ‖Neg ν 1 ∞ D P aplus r‖) D.J := by
    intro r hr s hs hrs
    exact norm_mono_nonneg ν ∞ (part_nonneg ν ∞ _) (Neg_mono ν 1 ∞ D P aplus hB hp hhi hr hs hrs)
  refine (hP.countable_not_continuousWithinAt.union hN.countable_not_continuousWithinAt).mono ?_
  intro r hr
  by_contra hbad
  have hp' : ContinuousWithinAt (fun s => ‖Pos ν 1 ∞ D P m s‖) D.J r := by
    by_contra! h
    exact hbad (Or.inl ⟨hr.1,h⟩)
  have hn' : ContinuousWithinAt (fun s => ‖Neg ν 1 ∞ D P aplus s‖) D.J r := by
    by_contra! h
    exact hbad (Or.inr ⟨hr.1,h⟩)
  have hg := (D.gamma_regular m aplus hm hp hlo hhi).1 r hr.1
  have hc : ContinuousWithinAt (fun s => max ‖Pos ν 1 ∞ D P m s‖ (D.gamma m aplus s * ‖Neg ν 1 ∞ D P aplus s‖)) D.J r := hp'.max (hg.mul hn')
  apply hr.2
  exact hc.congr (fun s hs => endpoint_formula ν D P m aplus hm hp hlo hhi s hs) (endpoint_formula ν D P m aplus hm hp hlo hhi r hr.1)

omit [Fact (1 ≤ q)] in
include P hB hm hp hlo hhi in
theorem exceptional_weak_countable
    (hc : ∀ x : Lp ℝ 1 ν, ContinuousOn (fun r => D.K m r x) D.J) :
    Set.Countable {r ∈ D.J | ∃ x : Lp ℝ 1 ν,
      ¬ ContinuousWithinAt (fun s => D.Z s x) D.J r} := by
  refine (exceptional_norm_countable ν D P m aplus hB hm hp hlo hhi).mono ?_
  rintro r ⟨hr,x,hx⟩
  refine ⟨hr,?_⟩
  intro hn
  have h : ContinuousWithinAt (fun s => D.K m s x / ‖D.K m s‖) D.J r := (hc x r hr).div hn (D.norm_K_pos m hm hlo r hr).ne'
  apply hx
  exact h.congr (fun s hs => D.normalize m hm hlo s hs x) (D.normalize m hm hlo r hr x)

end Family
end
end Steinwart
