import Lower
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace HJ
def logRate (p : ℕ→ℝ) (k : ℕ) : ℝ := -(Real.log (p k))/(k:ℝ)

theorem log_squeeze {p : ℕ→ℝ} {v A : ℝ} (hv : 0<v) (hA : 0<A)
    (hLower : ∀ k : ℕ, 0<k → A*Real.exp (-(v*(k:ℝ)))≤p k)
    (hUpper : ∀ c, 0<c → c<v → ∃ K : ℕ, ∀ k≥K, p k≤4*Real.exp (-(c*(k:ℝ)))) :
    Tendsto (logRate p) atTop (𝓝 v) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    let c := (max l 0+v)/2
    have hc : 0<c := by dsimp [c]; linarith [le_max_right l (0:ℝ)]
    have hcv : c<v := by dsimp [c]; linarith [max_lt hl hv]
    have hlc : l<c := by dsimp [c]; linarith [le_max_left l (0:ℝ)]
    obtain ⟨K,hK⟩ := hUpper c hc hcv
    obtain ⟨n,hn⟩ := exists_nat_gt (Real.log 4/(c-l))
    have hn' := (div_lt_iff₀ (sub_pos.mpr hlc)).mp hn
    refine eventually_atTop.mpr ⟨max 1 (max K n), ?_⟩
    intro k hk
    have hk0 : 0<k := by omega
    have hk0r : 0<(k:ℝ) := by exact_mod_cast hk0
    have hpk : 0<p k := (by positivity : 0<A*Real.exp (-(v*(k:ℝ)))).trans_le (hLower k hk0)
    have hlog := Real.log_le_log hpk (hK k (by omega))
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hlog
    have hnk : (n:ℝ)≤k := by exact_mod_cast (show n≤k by omega)
    have H := hn'.trans_le (mul_le_mul_of_nonneg_right hnk (sub_pos.mpr hlc).le)
    unfold logRate
    apply (lt_div_iff₀ hk0r).2
    nlinarith only [H,hlog]
  · intro b hb
    obtain ⟨n,hn⟩ := exists_nat_gt ((-Real.log A)/(b-v))
    have hn' := (div_lt_iff₀ (sub_pos.mpr hb)).mp hn
    refine eventually_atTop.mpr ⟨max 1 n,?_⟩
    intro k hk
    have hk0 : 0<k := by omega
    have hk0r : 0<(k:ℝ) := by exact_mod_cast hk0
    have hlog := Real.log_le_log (by positivity : 0<A*Real.exp (-(v*(k:ℝ)))) (hLower k hk0)
    rw [Real.log_mul hA.ne' (Real.exp_pos _).ne',Real.log_exp] at hlog
    have hnk : (n:ℝ)≤k := by exact_mod_cast (show n≤k by omega)
    have H := hn'.trans_le (mul_le_mul_of_nonneg_right hnk (sub_pos.mpr hb).le)
    unfold logRate
    apply (div_lt_iff₀ hk0r).2
    nlinarith only [H,hlog]

theorem protection_rate_at {m} {μ : Measure (Sample m)} [IsProbabilityMeasure μ]
    (facts : BirthFacts μ) (rn : RenewalInput μ) (hm : 2≤m) {f h}
    (mix : SourceMix μ f h) {θ : ℝ} (opt : MinPoint m θ)
    (sat : SaturationLaw (show 0<m by omega) μ (rate m θ)) :
    (∀ k : ℕ, 1≤k → θ/(1+θ)*Real.exp (-(rate m θ*(k:ℝ)))≤P μ k) ∧
      Tendsto (logRate (P μ)) atTop (𝓝 (rate m θ)) := by
  have hθ := opt.1
  have hθ1 := opt.2.1
  have hv := rate_pos hm hθ hθ1
  refine ⟨fun k hk => P_lower facts hm k hθ hθ1, ?_⟩
  apply log_squeeze hv (show 0<θ/(1+θ) by positivity)
    (fun k hk => P_lower facts hm k hθ hθ1)
  intro c hc hcv
  exact P_upper mix hc (early_super facts rn (show 0<m by omega) mix sat hc hcv)
end HJ
