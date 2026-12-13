import Numeric
open Set
namespace Alexander

theorem mvt_on_unit {f g : ℝ → ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a<b) :
    ∃ z ∈ Ioo a b, g z=(f b-f a)/(b-a) := by
  refine exists_hasDerivAt_eq_slope f g hab ?_ ?_
  · intro t ht
    exact (h t ⟨ha.trans ht.1,ht.2.trans hb⟩).continuousAt.continuousWithinAt
  · intro t ht
    exact h t ⟨ha.trans ht.1.le,ht.2.le.trans hb⟩

/-- After any point with nonnegative second derivative, the earlier derivative
is nondecreasing. This suffices to anchor the function from a checked point. -/
theorem one_turn {f g h : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (h t) t)
    (hs : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → 0 ≤ h v → 0 ≤ h u)
    (h0 : f 0=0) (h1 : f 1=0)
    {a x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hx : x ≤ 1)
    (hfa : 0 ≤ f a) (ha0 : a=0 → 0 ≤ g 0) : 0 ≤ f x := by
  by_contra! hfx
  have hax' : a<x := lt_of_le_of_ne hax (fun hh => hfx.not_ge (hh ▸ hfa))
  have hx' : x<1 := lt_of_le_of_ne hx (fun hh => by rw [hh,h1] at hfx; exact (lt_irrefl _ hfx))
  obtain ⟨u,hu,huv⟩ := mvt_on_unit hf ha hx hax'
  obtain ⟨v,hv,hvv⟩ := mvt_on_unit hf (ha.trans hax) le_rfl hx'
  have hu' : g u<0 := huv ▸ div_neg_of_neg_of_pos (by linarith) (sub_pos.2 hax')
  have hv' : 0<g v := hvv ▸ div_pos (by linarith) (sub_pos.2 hx')
  obtain ⟨t,ht,htv⟩ := mvt_on_unit hg (ha.trans hu.1.le) hv.2.le (hu.2.trans hv.1)
  have ht' : 0≤h t := (htv ▸ div_pos (sub_pos.2 (hu'.trans hv')) (sub_pos.2 (hu.2.trans hv.1))).le
  have hmon (w : ℝ) (hw₀ : 0≤w) (hwu : w≤u) : g w ≤ g u := by
    rcases eq_or_lt_of_le hwu with eq|lt
    · simp [eq]
    obtain ⟨j,hj,hjv⟩ := mvt_on_unit hg hw₀ (hu.2.le.trans hx) lt
    have H := hs j t (hw₀.trans hj.1.le) (hj.2.le.trans ht.1.le) (ht.2.le.trans hv.2.le) ht'
    rw [hjv] at H
    exact sub_nonneg.1 (by simpa using (le_div_iff₀ (sub_pos.2 lt)).1 H)
  rcases ha.eq_or_lt with h|h
  · exact hu'.not_ge ((ha0 h.symm).trans (hmon 0 le_rfl (ha.trans hu.1.le)))
  · obtain ⟨w,hw,hwv⟩ := mvt_on_unit hf le_rfl (hax.trans hx) h
    have hh := hmon w hw.1.le (hw.2.le.trans hu.1.le)
    have hpos : 0 ≤ g w := by rw [hwv,h0]; exact div_nonneg (by simpa using hfa) (by linarith)
    exact hu'.not_ge (hpos.trans hh)

#print axioms one_turn
end Alexander
