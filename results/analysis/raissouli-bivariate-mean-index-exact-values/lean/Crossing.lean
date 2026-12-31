import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
noncomputable section
open Real Set Function Filter
open scoped Topology
namespace Raissouli

-- A unique change from negative to positive on the positive half-line.
def Crossing (f:ℝ→ℝ) (c:ℝ) : Prop :=
  0<c ∧ f c=0 ∧ (∀ t,0<t→t<c→f t<0) ∧ (∀ t,c<t→0<f t)

theorem Crossing.unique {f:ℝ→ℝ} {c:ℝ} (h:Crossing f c) :
    ∀ t,0<t→f t=0→t=c := by
  intro t ht hz
  rcases lt_trichotomy t c with hl|he|hg
  · linarith [h.2.2.1 t ht hl]
  · exact he
  · linarith [h.2.2.2 t hg]

theorem increasing_cross {f:ℝ→ℝ} (hc:ContinuousOn f (Ici 0))
    (hm:StrictMonoOn f (Ici 0)) (h0:f 0<0) (hp:∃ b:ℝ,0≤b∧0<f b) :
    ∃ c,Crossing f c := by
  obtain ⟨b,hb,hfb⟩ := hp
  have H := intermediate_value_Icc hb (hc.mono (show Icc 0 b⊆Ici 0 from fun _ hx=>hx.1))
  have hz : (0:ℝ)∈Icc (f 0) (f b) := ⟨h0.le,hfb.le⟩
  obtain ⟨c,hc',hcz⟩ := H hz
  have hcp : 0<c := by
    rcases hc'.1.eq_or_lt with he|hl
    · rw [← he] at hcz; linarith
    · exact hl
  refine ⟨c,hcp,hcz,?_ ,?_⟩
  · intro t ht htc
    have H := hm (show t∈Ici 0 from ht.le) (show c∈Ici 0 from hcp.le) htc
    linarith
  · intro t hct
    have H := hm (show c∈Ici 0 from hcp.le) (show t∈Ici 0 from (hcp.trans hct).le) hct
    linarith

-- If f starts at zero, decreases strictly, then increases strictly and
-- becomes positive, it has exactly one positive crossing.
theorem crossing_from_deriv {f:ℝ→ℝ} {c:ℝ} (hc:0<c)
    (hcont:ContinuousOn f (Ici 0)) (h0:f 0=0)
    (hneg:∀ t,0<t→t<c→deriv f t<0)
    (hpos:∀ t,c<t→0<deriv f t)
    (hex:∃ b,0≤b∧0<f b) :
    ∃ τ,Crossing f τ ∧ c<τ := by
  have hdec : StrictAntiOn f (Icc 0 c) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hcont.mono (fun x hx=>hx.1))
    intro t ht
    rw [interior_Icc] at ht
    exact hneg t ht.1 ht.2
  have hinc : StrictMonoOn f (Ici c) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (hcont.mono (fun x hx=>hc.le.trans hx))
    intro t ht
    rw [interior_Ici] at ht
    exact hpos t ht
  have before (t:ℝ) (ht:0<t) (htc:t≤c) : f t<0 := by
    have H := hdec (show (0:ℝ)∈Icc 0 c from ⟨le_rfl,hc.le⟩) (show t∈Icc 0 c from ⟨ht.le,htc⟩) ht
    linarith
  have hfc := before c hc le_rfl
  obtain ⟨b,hb,hfb⟩ := hex
  have hbc : c<b := by
    by_contra hn
    have hh : b≤c := not_lt.mp hn
    rcases hb.eq_or_lt with he|ht
    · rw [← he,h0] at hfb; linarith
    · linarith [before b ht hh]
  have H := intermediate_value_Icc hbc.le (hcont.mono (show Icc c b⊆Ici 0 from fun _ hx=>hc.le.trans hx.1))
  obtain ⟨τ,hτ,hz⟩ := H (show (0:ℝ)∈Icc (f c) (f b) from ⟨hfc.le,hfb.le⟩)
  have hcτ : c<τ := by
    rcases hτ.1.eq_or_lt with he|hlt
    · rw [← he] at hz; linarith
    · exact hlt
  refine ⟨τ,⟨hc.trans hcτ,hz,?_ ,?_⟩,hcτ⟩
  · intro t ht htτ
    by_cases htc:t≤c
    · exact before t ht htc
    · have H := hinc (show t∈Ici c from (not_le.mp htc).le) (show τ∈Ici c from hcτ.le) htτ
      linarith
  · intro t hτt
    have H := hinc (show τ∈Ici c from hcτ.le) (show t∈Ici c from (hcτ.trans hτt).le) hτt
    linarith

-- The stationary condition controls the unique global maximum of f(t)/t.
theorem ratio_maximum {f fp h:ℝ→ℝ} {τ:ℝ} (hτ:Crossing h τ)
    (hf:∀ t,0<t→HasDerivAt f (fp t) t)
    (hh:∀ t,0<t→h t=f t-t*fp t) :
    (∀ t,0<t→f t/t≤f τ/τ) ∧
    (∀ t,0<t→f t/t=f τ/τ→t=τ) ∧
    f τ/τ=fp τ := by
  let w := fun t:ℝ=>f t/t
  have hd (t:ℝ) (ht:0<t) : HasDerivAt w (-h t/t^2) t := by
    have H := (hf t ht).div (hasDerivAt_id t) ht.ne'
    have he : -h t/t^2=(fp t*t-f t*1)/t^2 := by rw [hh t ht]; ring
    rw [he]
    exact H
  have hc : ContinuousOn w (Ioi 0) := fun t ht=>(hd t ht).continuousAt.continuousWithinAt
  have hi : StrictMonoOn w (Ioc 0 τ) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) (hc.mono (fun x hx=>hx.1))
    intro t ht
    rw [interior_Ioc] at ht
    rw [(hd t ht.1).deriv]
    exact div_pos (neg_pos.mpr (hτ.2.2.1 t ht.1 ht.2)) (sq_pos_of_pos ht.1)
  have ha : StrictAntiOn w (Ici τ) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (hc.mono (fun x hx=>hτ.1.trans_le hx))
    intro t ht
    rw [interior_Ici] at ht
    rw [(hd t (hτ.1.trans ht)).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hτ.2.2.2 t ht)) (sq_pos_of_pos (hτ.1.trans ht))
  have hbest (t:ℝ) (ht:0<t) (hne:t≠τ) : w t<w τ := by
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact hi (show t∈Ioc 0 τ from ⟨ht,hlt.le⟩) (show τ∈Ioc 0 τ from ⟨hτ.1,le_rfl⟩) hlt
    · exact ha (show τ∈Ici τ by simp) hgt.le hgt
  refine ⟨?_,?_,?_⟩
  · intro t ht
    by_cases he:t=τ
    · rw [he]
    · exact (hbest t ht he).le
  · intro t ht he
    by_contra hn
    exact (hbest t ht hn).ne he
  · have H := hh τ hτ.1
    rw [hτ.2.1] at H
    exact (div_eq_iff hτ.1.ne').mpr (by nlinarith)

end Raissouli
