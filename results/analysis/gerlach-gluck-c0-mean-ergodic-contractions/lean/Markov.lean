import Mean
import MarkovLimits
noncomputable section
open Filter Set Topology Finset
namespace GG

/-- Norris, Markov Chains, Thms 1.5.3–5 and 1.8.4–5: for a countable
stochastic matrix, each diagonal sequence either vanishes asymptotically or
has a positive limit along the multiples of a positive period. -/
def ReturnLimitInput : Prop :=
  ∀ Q : ℕ → ℕ → ℝ, Stochastic Q → ∀ j : ℕ,
    Tendsto (fun n => p Q n j j) atTop (𝓝 0) ∨
    ∃ (d : ℕ) (c : ℝ), 0 < d ∧ 0 < c ∧
      Tendsto (fun k => p Q (d*k) j j) atTop (𝓝 c)

/-- The first-hitting-time distribution and strong Markov decomposition
(Norris Thm 1.4.2). Includes mass lost at an infinite hitting time. -/
def FirstHitInput : Prop :=
  ∀ Q : ℕ → ℕ → ℝ, Stochastic Q → ∀ i j : ℕ,
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ Summable a ∧ (∑' k, a k) ≤ 1 ∧
      ∀ n, p Q n i j = ∑ k ∈ range (n+1), a k * p Q (n-k) j j

variable {𝕜 : Type*} [RCLike 𝕜]

theorem column_decay (R : ReturnLimitInput) (F : FirstHitInput)
    {T : C0 𝕜 →L[𝕜] C0 𝕜} (hp : Positive T) (hc : ‖T‖ ≤ 1)
    {j : ℕ} (h : Tendsto (diagAvg (fun n => q T n j j)) atTop (𝓝 0)) :
    ∀ i, Tendsto (fun n => ((T^n) (e 𝕜 j)) i) atTop (𝓝 0) := by
  let Q := cemetery T
  have hQ : Stochastic Q := cemetery_stochastic hp hc
  have E (n i j : ℕ) : p Q n (i+1) (j+1) = q T n i j := (cemetery_power hp n).2 i j
  have hd : Tendsto (fun n => q T n j j) atTop (𝓝 0) := by
    rcases R Q hQ (j+1) with H | ⟨d,c,hd,hc',H⟩
    · simpa only [E] using H
    · exact False.elim (no_periodic (fun n => q T n j j) (fun n => q_nonneg hp n j j)
          h d hd c hc' (by simpa only [E] using H))
  intro i
  obtain ⟨a,ha,hs,_,he⟩ := F Q hQ (i+1) (j+1)
  simp only [E] at he
  have H := hit_convolution a (fun n => q T n j j) ha hs
    (fun n => ⟨q_nonneg hp n j j,q_le hp hc n j j⟩) hd
  have H' : Tendsto (fun n => q T n i j) atTop (𝓝 0) :=
    H.congr' (Eventually.of_forall fun n => (he n).symm)
  have H'' := (RCLike.continuous_ofReal : Continuous (RCLike.ofReal : ℝ → 𝕜)).continuousAt.tendsto.comp H'
  simpa only [Function.comp_def,RCLike.ofReal_zero,q_real hp] using H''

end GG
