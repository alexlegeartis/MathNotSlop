import Normal
open Filter Topology
namespace Synge

theorem normal_orbit {f : ℂ → ℂ} {t z : ℂ} (ht : ‖t‖ < 1)
    (hf : AnalyticAt ℂ f 0) (ho : ∀ n : ℕ, AnalyticAt ℂ f (t^n*z)) :
    AnalyticAt ℂ (normalSum t f) z := by
  let A (w : ℂ) := AnalyticAt ℂ (normalSum t f) w ∧
    ∀ᶠ u in 𝓝 w, Summable (fun n : ℕ => t^n*f (t^n*u))
  obtain ⟨ha,hs⟩ := normal_analytic ht hf
  have H : ∀ᶠ w in 𝓝 (0:ℂ), A w :=
    ha.eventually_analyticAt.and (hs.mono fun _ h => h.1).eventually_nhds
  have htend : Tendsto (fun n : ℕ => t^n*z) atTop (𝓝 (0:ℂ)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht).mul_const z
  have step (w : ℂ) (hw : AnalyticAt ℂ f w) (h : A (t*w)) : A w := by
    have Hc : AnalyticAt ℂ (fun u : ℂ => t*u) w := analyticAt_const.mul analyticAt_id
    have hs' : ∀ᶠ u in 𝓝 w, Summable (fun n : ℕ => t^n*f (t^n*u)) := by
      filter_upwards [Hc.continuousAt.eventually h.2] with u hu
      apply (summable_nat_add_iff 1).mp
      refine (hu.mul_left t).congr ?_
      intro n
      simp only [pow_succ]
      ring_nf
    refine ⟨?_,hs'⟩
    have hp : AnalyticAt ℂ (fun u => f u + t * normalSum t f (t*u)) w :=
      hw.add (analyticAt_const.mul (h.1.comp Hc))
    apply hp.congr
    filter_upwards [hs'] with u hu
    change f u + t * normalSum t f (t*u) = normalSum t f u
    unfold normalSum
    rw [hu.tsum_eq_zero_add,pow_zero,one_mul,one_mul,← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro n
    rw [pow_succ]
    ring_nf
  obtain ⟨n,hn⟩ := (htend.eventually H).exists
  have back (m : ℕ) : A (t^m*z) → A z := by
    induction m with
    | zero => simp
    | succ k ih =>
      intro hk
      apply ih
      apply step _ (ho k)
      rwa [pow_succ',mul_assoc] at hk
  exact (back n hn).1
end Synge
