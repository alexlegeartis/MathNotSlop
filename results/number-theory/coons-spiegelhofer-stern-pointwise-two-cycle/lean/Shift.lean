import Base
open Filter Topology
namespace CSS
theorem parity_shift (f : ℕ → ℝ) {t : ℕ} {a b : ℝ}
    (ha : Tendsto (fun h => f (t+2*h)) atTop (𝓝 a))
    (hb : Tendsto (fun h => f (t+2*h+1)) atTop (𝓝 b)) :
    (Tendsto (fun h => f (2*h)) atTop (𝓝 a) ∧ Tendsto (fun h => f (2*h+1)) atTop (𝓝 b)) ∨
    (Tendsto (fun h => f (2*h)) atTop (𝓝 b) ∧ Tendsto (fun h => f (2*h+1)) atTop (𝓝 a)) := by
  by_cases h : t%2=0
  · left
    constructor
    · apply (tendsto_add_atTop_iff_nat (t/2)).mp
      exact ha.congr' (Eventually.of_forall fun n => congrArg f (by omega))
    · apply (tendsto_add_atTop_iff_nat (t/2)).mp
      exact hb.congr' (Eventually.of_forall fun n => congrArg f (by omega))
  · right
    constructor
    · apply (tendsto_add_atTop_iff_nat (t/2+1)).mp
      exact hb.congr' (Eventually.of_forall fun n => congrArg f (by omega))
    · apply (tendsto_add_atTop_iff_nat (t/2)).mp
      exact ha.congr' (Eventually.of_forall fun n => congrArg f (by omega))
theorem no_full_limit (f : ℕ → ℝ) {t : ℕ} {a b : ℝ}
    (ha : Tendsto (fun h => f (t+2*h)) atTop (𝓝 a))
    (hb : Tendsto (fun h => f (t+2*h+1)) atTop (𝓝 b)) (hne : a ≠ b) :
    ¬∃ c, Tendsto f atTop (𝓝 c) := by
  rintro ⟨c,hc⟩
  have ea : Tendsto (fun h : ℕ => t+2*h) atTop atTop :=
    tendsto_atTop.2 fun n => eventually_atTop.2 ⟨n,fun i hi => by omega⟩
  have eb : Tendsto (fun h : ℕ => t+2*h+1) atTop atTop :=
    tendsto_atTop.2 fun n => eventually_atTop.2 ⟨n,fun i hi => by omega⟩
  exact hne ((tendsto_nhds_unique ha (hc.comp ea)).trans (tendsto_nhds_unique (hc.comp eb) hb))
end CSS
