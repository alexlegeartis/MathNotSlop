import SourceRegimes
import IndependentLimit
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

/-- Precisely the existing scalar comparison from Janson v1 proof of
    Theorem 18.7, printed pp95–96: Eq.(18.44), Eq.(18.46), and the paragraph
    after Eq.(18.46). No assertion about joint extrema is assumed here. -/
def TiltRelativePrior : Prop :=
  ∀ (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (h0 : 0<w 0) (tau : ℝ) (ht : TiltOK w tau)
    (T : ℕ→ℝ) (hT : ∀ n,TiltOK w (T n)),
    Tendsto T atTop (𝓝 tau) → (∃ u : ℝ,tau<u∧TiltOK w u) →
    ∀ m : ℕ→ℕ,
    (∀ n,0<n → meanR (tilt w hw h0 (T n) (hT n))=(m n:ℝ)/(n:ℝ)) →
    Tendsto (fun n=>(m n:ℝ)/(n:ℝ)) atTop (𝓝 (meanR (tilt w hw h0 tau ht))) →
    Tendsto (fun n : ℕ=>Real.log n*((m n:ℝ)/(n:ℝ)-meanR (tilt w hw h0 tau ht))) atTop (𝓝 0) →
    ∃ (b : ℕ→ℕ) (e : ℕ→ℝ≥0∞),Tendsto e atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,RelativeClose (tilt w hw h0 tau ht) (tilt w hw h0 (T n) (hT n)) (b n) (e n)) ∧
      Tendsto (fun n : ℕ=>(n:ℝ≥0∞)*(tilt w hw h0 tau ht).prob (tailSet (b n))) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ=>(n:ℝ≥0∞)*(tilt w hw h0 (T n) (hT n)).prob (tailSet (b n))) atTop (𝓝 0)

theorem moving_central_offset (P : ℕ→DLaw ℕ) (m : ℕ→ℕ)
    (hm : ∀ n,0<n→meanR (P n)=(m n:ℝ)/(n:ℝ)) :
    Tendsto (centralOffset P m) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold centralOffset
  rw [hm n hn]
  have Hn : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rw [mul_div_cancel₀ _ Hn,sub_self,zero_div]

/-- Fixed tilted law, central fluctuations, all fixed upper ranks. -/
theorem pinned_source_fixed (hLLT : LLTPrior) (hreg : TiltRegularityPrior) (halloc : AllocationEquivPrior)
    (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (h0 : 0<w 0) (hu : ∀ H : ℕ,∃ k,H≤k∧0<w k)
    (g : ℕ) (hg : WeightSpan w g) (tau : ℝ) (ht : TiltOK w tau)
    (hs : squareTail (tilt w hw h0 tau ht) 0≠⊤) (hv : 0<varianceR (tilt w hw h0 tau ht))
    (m : ℕ→ℕ) (hdiv : ∀ n,g∣m n) (hz : ∀ n,0<Z w n (m n) (m n))
    (hc : Tendsto (centralOffset (fun _=>tilt w hw h0 tau ht) m) atTop (𝓝 0))
    {den : ℝ} (hd : 0<den) (hdens : Tendsto (fun n=>(m n:ℝ)/(n:ℝ)) atTop (𝓝 den))
    (j : ℕ) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ n in atTop,TVClose (topLaw (tilt w hw h0 tau ht) n j) (allocTop w hw n (m n) j (hz n)) (ENNReal.ofReal ε) :=
  pinned_source_central hLLT hreg halloc w hw h0 hu g hg tau ht (fun _=>tau) (fun _=>ht) tendsto_const_nhds
    (fun _=>Or.inl le_rfl) (fun _=>hs) hs hv m hdiv hz hc hd hdens j ε he

/-- Moving comparison law, including approach from below to a
    finite-variance boundary. The source parameter τ_n is exactly the
    tilt with mean m/n. Its continuity and existence follow from the
    original Lemmas 3.1, 4.2, 12.2. -/
theorem pinned_source_moving (hLLT : LLTPrior) (hreg : TiltRegularityPrior) (halloc : AllocationEquivPrior)
    (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (h0 : 0<w 0) (hu : ∀ H : ℕ,∃ k,H≤k∧0<w k)
    (g : ℕ) (hg : WeightSpan w g) (tau : ℝ) (ht : TiltOK w tau)
    (T : ℕ→ℝ) (hT : ∀ n,TiltOK w (T n)) (hTc : Tendsto T atTop (𝓝 tau))
    (hdom : ∀ n,T n≤tau ∨ ∃ u : ℝ,T n<u ∧ tau<u ∧ TiltOK w u)
    (hfinite : ∀ n,squareTail (tilt w hw h0 (T n) (hT n)) 0≠⊤)
    (hs : squareTail (tilt w hw h0 tau ht) 0≠⊤) (hv : 0<varianceR (tilt w hw h0 tau ht))
    (m : ℕ→ℕ) (hdiv : ∀ n,g∣m n) (hz : ∀ n,0<Z w n (m n) (m n))
    (hmean : ∀ n,0<n→meanR (tilt w hw h0 (T n) (hT n))=(m n:ℝ)/(n:ℝ))
    {den : ℝ} (hd : 0<den) (hdens : Tendsto (fun n=>(m n:ℝ)/(n:ℝ)) atTop (𝓝 den))
    (j : ℕ) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ n in atTop,TVClose (topLaw (tilt w hw h0 (T n) (hT n)) n j) (allocTop w hw n (m n) j (hz n)) (ENNReal.ofReal ε) :=
  pinned_source_central hLLT hreg halloc w hw h0 hu g hg tau ht T hT hTc hdom hfinite hs hv m hdiv hz
    (moving_central_offset _ _ hmean) hd hdens j ε he

/-- Relaxed fixed-law comparison in the interior, m/n=λ+o(1/log n).
    Source's scalar analytic Eq.(18.46) is explicit and the joint upper
    vector transfer, including ties, is proved here. -/
theorem pinned_source_relaxed_fixed (hLLT : LLTPrior) (hreg : TiltRegularityPrior) (halloc : AllocationEquivPrior)
    (hrel : TiltRelativePrior)
    (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (h0 : 0<w 0) (hu : ∀ H : ℕ,∃ k,H≤k∧0<w k)
    (g : ℕ) (hg : WeightSpan w g) (tau : ℝ) (ht : TiltOK w tau)
    (T : ℕ→ℝ) (hT : ∀ n,TiltOK w (T n)) (hTc : Tendsto T atTop (𝓝 tau))
    (hdom : ∀ n,T n≤tau ∨ ∃ u : ℝ,T n<u ∧ tau<u ∧ TiltOK w u)
    (hint : ∃ u : ℝ,tau<u∧TiltOK w u)
    (hfinite : ∀ n,squareTail (tilt w hw h0 (T n) (hT n)) 0≠⊤)
    (hs : squareTail (tilt w hw h0 tau ht) 0≠⊤) (hv : 0<varianceR (tilt w hw h0 tau ht))
    (m : ℕ→ℕ) (hdiv : ∀ n,g∣m n) (hz : ∀ n,0<Z w n (m n) (m n))
    (hmean : ∀ n,0<n→meanR (tilt w hw h0 (T n) (hT n))=(m n:ℝ)/(n:ℝ))
    (hd : 0<meanR (tilt w hw h0 tau ht))
    (hdens : Tendsto (fun n=>(m n:ℝ)/(n:ℝ)) atTop (𝓝 (meanR (tilt w hw h0 tau ht))))
    (hslow : Tendsto (fun n : ℕ=>Real.log n*((m n:ℝ)/(n:ℝ)-meanR (tilt w hw h0 tau ht))) atTop (𝓝 0))
    (j : ℕ) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ n in atTop,TVClose (topLaw (tilt w hw h0 tau ht) n j) (allocTop w hw n (m n) j (hz n)) (ENNReal.ofReal ε) := by
  obtain ⟨b,e,he0,hre,hp,hq⟩ := hrel w hw h0 tau ht T hT hTc hint m hmean hdens hslow
  have H0 := (tilt_pos_iff w hw h0 tau ht 0).mpr h0
  have HQ0 : ∀ n,tilt w hw h0 (T n) (hT n) 0≠0 := fun n=>(tilt_pos_iff w hw h0 (T n) (hT n) 0).mpr h0
  have Hpos : ∃ k:ℕ,0<k∧tilt w hw h0 tau ht k≠0 := by
    obtain ⟨k,hk,hpk⟩ := hu 1
    exact ⟨k,hk,(tilt_pos_iff w hw h0 tau ht k).mpr hpk⟩
  have HA := obs_independent_limit (tilt w hw h0 tau ht) (fun n=>tilt w hw h0 (T n) (hT n))
    H0 HQ0 Hpos b e he0 hre hp hq j (ε/2) (half_pos he)
  have HB := pinned_source_moving hLLT hreg halloc w hw h0 hu g hg tau ht T hT hTc hdom hfinite hs hv
    m hdiv hz hmean hd hdens j (ε/2) (half_pos he)
  filter_upwards [HA,HB] with n ha hb
  have H := tv_trans ha hb
  rw [← ENNReal.ofReal_add (half_pos he).le (half_pos he).le,add_halves] at H
  exact H

end
end Janson

