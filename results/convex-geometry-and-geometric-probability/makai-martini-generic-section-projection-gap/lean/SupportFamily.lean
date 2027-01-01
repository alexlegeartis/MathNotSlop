import SupportCombine
open scoped Topology BigOperators
open Set Metric TopologicalSpace
namespace MM
noncomputable section
/-- Derive the precise perturbation family by compact uniform positivity, using
    only the classical smoothing, curvature criterion and support metric. -/
theorem supportFamily_of_classical (approx : SmoothApproximation)
    (realize : CurvatureRealization) (metric : SupportMetric) : SmoothSupportFamily := by
  intro d I _ K hd hK ε hε h g hh hg hgrad heven
  obtain ⟨K₀,h₀,g₀,hK₀,hnear,hheight,hh₀,hg₀,hgrad₀,hcurve₀,heven₀⟩ :=
    approx d K hd hK (ε/2) (by positivity)
  obtain ⟨a,ρ,hρ,hmarg₀⟩ := height_margin hK₀ hheight
  let δ := min (ε/2) (ρ/2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδε : δ ≤ ε/2 := min_le_left _ _
  have hδρ : δ ≤ ρ/2 := min_le_right _ _
  let F : (I → ℝ) × V d → ℝ := fun p => δ - |mix h₀ h p.1 p.2 - h₀ p.2|
  have hF : Continuous F := continuous_const.sub
    (((mix_cont hh₀.continuous (fun i => (hh i).continuous)).sub
      (hh₀.continuous.comp continuous_snd)).abs)
  have hF₀ : ∀ u ∈ {u : V d | unit u}, 0 < F (0,u) := by
    intro u hu
    simpa [F,mix] using hδ
  obtain ⟨r₁,hr₁,closeH⟩ := positive_tube compact_unit hF hF₀
  let T : (I → ℝ) × (V d × V d) → ℝ :=
    fun p => mix (curve h₀ g₀) (fun i => curve (h i) (g i)) p.1 p.2
  have hT : Continuous T := mix_cont (curve_cont hh₀.continuous hg₀)
    (fun i => curve_cont (hh i).continuous (hg i))
  have hT₀ : ∀ p ∈ tangentPairs, 0 < T (0,p) := by
    intro p hp
    simpa [T,mix] using hcurve₀ p hp
  obtain ⟨r₂,hr₂,posC⟩ := positive_tube compact_tangent hT hT₀
  refine ⟨jet h₀ g₀,min r₁ r₂,smooth_jet (hh₀.of_le (by norm_num)) hg₀,
    lt_min hr₁ hr₂,?_⟩
  intro c hc
  have hc₁ := hc.trans_le (min_le_left r₁ r₂)
  have hc₂ := hc.trans_le (min_le_right r₁ r₂)
  have hhclose : ∀ u, unit u → |mix h₀ h c u - h₀ u| < δ := by
    intro u hu
    exact sub_pos.mp (closeH c hc₁ u hu)
  have hcurve : ∀ p ∈ tangentPairs, 0 < curve (mix h₀ h c) (mix g₀ g c) p := by
    intro p hp
    rw [curve_mix c p hg₀ hg]
    exact posC c hc₂ p hp
  have hmargin : margin (mix h₀ h c) a (ρ/2) := by
    intro u hu
    have hh := (abs_lt.mp (hhclose u hu)).1
    have hm := hmarg₀ u hu
    linarith
  obtain ⟨L,hL,hsym,hunique⟩ := realize d hd (mix h₀ h c) (mix g₀ g c)
    (mix_smooth c hh₀ hh) (mix_smooth c hg₀ hg) (mix_grad c hgrad₀ hgrad)
    hcurve ⟨a,ρ/2,by positivity,hmargin⟩
  have hheightL := height_from_jet hunique
  have hdist : dist L K₀ ≤ δ := metric d L K₀ _ _ hL hK₀ hheightL hheight δ hδ.le
    (fun u hu => (hhclose u hu).le)
  refine ⟨L,hL,?_,?_,?_⟩
  · have htri := dist_triangle L K₀ K
    linarith
  · intro hs
    exact hsym (mix_even c (heven₀ hs) heven)
  · intro u hu
    have hh := hunique u hu
    rw [jet_mix c u] at hh
    exact hh
end
end MM
