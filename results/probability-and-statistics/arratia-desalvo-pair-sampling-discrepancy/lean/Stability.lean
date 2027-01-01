import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
open Filter Set Topology
theorem peakStability {a c : ℝ} {f : ℝ → ℝ} {x : ℕ → ℝ}
    (hc : a < c) (hl : StrictMonoOn f (Ioo a c)) (hr : StrictAntiOn f (Ioi c))
    (hm : ∀ t, a < t → t ≠ c → f t < f c)
    (hx : ∀ n, a < x n) (ht : Tendsto (fun n => f (x n)) atTop (𝓝 (f c))) :
    Tendsto x atTop (𝓝 c) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    by_cases h : a < b
    · filter_upwards [ht.eventually (Ioi_mem_nhds (hm b h hb.ne))] with n hn
      exact lt_of_not_ge fun hnb =>
        (not_lt_of_ge (hl.monotoneOn ⟨hx n, hnb.trans_lt hb⟩ ⟨h,hb⟩ hnb)) hn
    · exact Eventually.of_forall fun n => (le_of_not_gt h).trans_lt (hx n)
  · intro b hb
    filter_upwards [ht.eventually (Ioi_mem_nhds (hm b (hc.trans hb) hb.ne'))] with n hn
    exact lt_of_not_ge fun hbn =>
      (not_lt_of_ge (hr.antitoneOn hb (hb.trans_le hbn) hbn)) hn
