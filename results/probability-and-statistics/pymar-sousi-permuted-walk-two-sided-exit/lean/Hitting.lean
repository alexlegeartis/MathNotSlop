import Coin
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

noncomputable section
open MeasureTheory MeasureTheory.Measure Finset Set Filter
open scoped Classical ENNReal BigOperators
namespace PS
variable {S : Type*}

-- True first hitting time (infinite if the trajectory never hits).
def tau (step : S→Bool→S) (hit : S→Prop) (s : S) (ω : ℕ→Bool) : ℝ≥0∞ :=
  if h : ∃ t,hit (run step s ω t) then (Nat.find h:ℝ≥0∞) else ∞

def indicatorLive (step : S→Bool→S) (hit : S→Prop) (s : S) (t : ℕ) (ω : ℕ→Bool) : ℝ≥0∞ :=
  (survivalEvent step hit s t).indicator (1 : (ℕ→Bool)→ℝ≥0∞) ω

theorem indicatorLive_meas (step : S→Bool→S) (hit : S→Prop) (s : S) (t : ℕ) :
    Measurable (indicatorLive step hit s t) := measurable_const.indicator (survival_meas step hit s t)

theorem tau_eq_sum (step : S→Bool→S) (hit : S→Prop) (habs : ∀ s,hit s→∀ b,step s b=s)
    (s : S) (ω : ℕ→Bool) : tau step hit s ω=∑' t,indicatorLive step hit s t ω := by
  unfold tau
  by_cases hh : ∃ t,hit (run step s ω t)
  · rw [dif_pos hh]
    have he (t : ℕ) : indicatorLive step hit s t ω=if t<Nat.find hh then 1 else 0 := by
      by_cases ht : t<Nat.find hh
      · have hn := Nat.find_min hh ht
        simp [indicatorLive,survivalEvent,hn,ht]
      · have h' : hit (run step s ω t) := by
          rw [run_stays step hit habs s ω (Nat.find hh) t (Nat.le_of_not_gt ht) (Nat.find_spec hh)]
          exact Nat.find_spec hh
        simp [indicatorLive,survivalEvent,h',ht]
    simp_rw [he]
    rw [tsum_eq_sum (s:=range (Nat.find hh)) (fun t ht=>if_neg (fun h=>ht (mem_range.mpr h)))]
    calc
      (Nat.find hh:ℝ≥0∞) = ∑ t ∈ range (Nat.find hh),(1:ℝ≥0∞) := by simp
      _ = ∑ t ∈ range (Nat.find hh),(if t<Nat.find hh then 1 else 0) := by
        apply sum_congr rfl
        intro t ht
        rw [if_pos (mem_range.mp ht)]
  · rw [dif_neg hh]
    have he (t : ℕ) : indicatorLive step hit s t ω=1 := by
      have hn : ¬hit (run step s ω t) := fun h=>hh ⟨t,h⟩
      simp [indicatorLive,survivalEvent,hn]
    simp_rw [he]
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]

theorem tau_meas (step : S→Bool→S) (hit : S→Prop) (habs : ∀ s,hit s→∀ b,step s b=s) (s : S) :
    Measurable (tau step hit s) := by
  have he : tau step hit s=fun ω=>∑' t,indicatorLive step hit s t ω := funext (tau_eq_sum step hit habs s)
  rw [he]
  exact Measurable.ennreal_tsum (indicatorLive_meas step hit s)

def exitMean (step : S→Bool→S) (hit : S→Prop) (s : S) : ℝ≥0∞ := ∫⁻ ω,tau step hit s ω ∂coinStream

theorem exitMean_tail (step : S→Bool→S) (hit : S→Prop) (habs : ∀ s,hit s→∀ b,step s b=s) (s : S) :
    exitMean step hit s=∑' t,ENNReal.ofReal (avg step (live hit) t s) := by
  unfold exitMean
  simp_rw [tau_eq_sum step hit habs s]
  rw [lintegral_tsum (fun t=>(indicatorLive_meas step hit s t).aemeasurable)]
  simp_rw [indicatorLive,lintegral_indicator_one (survival_meas step hit s _),survival_mass]

theorem exitMean_bellman (step : S→Bool→S) (hit I : S→Prop)
    (hI : ∀ s,I s→∀ b,I (step s b)) (habs : ∀ s,hit s→∀ b,step s b=s)
    (h : S→ℝ) (H : ℝ) (hpos : ∀ s,I s→0≤h s) (hbound : ∀ s,I s→h s≤H)
    (hzero : ∀ s,I s→hit s→h s=0)
    (hbell : ∀ s,I s→¬hit s→h s=1+next step h s)
    (s : S) (hs : I s) : exitMean step hit s=ENNReal.ofReal (h s) := by
  have Hs := bellman_mean step hit I hI habs h H hpos hbound hzero hbell s hs
  have hn (n : ℕ) : 0≤avg step (live hit) n s :=
    avg_nonneg_on step I hI _ (fun x _=>by unfold live; split <;> norm_num) n s hs
  rw [exitMean_tail step hit habs,←ENNReal.ofReal_tsum_of_nonneg hn Hs.summable,Hs.tsum_eq]

theorem finite_ae_of_mean (step : S→Bool→S) (hit : S→Prop) (habs : ∀ s,hit s→∀ b,step s b=s) (s : S)
    (h : exitMean step hit s≠∞) : ∀ᵐ ω ∂coinStream, ∃ t,hit (run step s ω t) := by
  have H := ae_lt_top (tau_meas step hit habs s) h
  filter_upwards [H] with ω hw
  by_contra hn
  have e : tau step hit s ω=∞ := by simp [tau,hn]
  exact hw.ne e
end PS
