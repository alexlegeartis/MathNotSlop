import CapGridFinish

namespace OSP.Furedi

theorem normalized_rect (ext : RectangleSources) (W H X : ℤ)
    (hw : 0<W) (hh : 0<H) (hx : 0≤X) (rs : List ℝ)
    (rad : ∀ r ∈ rs, 0≤r ∧ (N:ℝ)*r≤(X:ℝ))
    (cost : (rect W H X:ℝ) ≤ (N:ℝ)^2*weights rs) :
    Coverable rs (centeredRectangle ((W:ℝ)/(N:ℝ)) ((H:ℝ)/(N:ℝ))) := by
  have hn : 0 < (N:ℝ) := by norm_num [N]
  apply Coverable.scaleDown (N:ℝ) hn
  have rr : radiiBound (rs.map ((N:ℝ)*·)) X := by
    intro r hr
    obtain ⟨s,h, rfl⟩ := List.mem_map.mp hr
    exact ⟨mul_nonneg hn.le (rad s h).1,(rad s h).2⟩
  have a := rounded_rect_cover ext W H X hw hh hx _ rr (by simpa [weight_scale] using cost)
  apply a.mono
  intro z hz
  change |z.1/(N:ℝ)| ≤ ((W:ℝ)/(N:ℝ))/2 ∧ |z.2/(N:ℝ)| ≤ ((H:ℝ)/(N:ℝ))/2 at hz
  have h1 := hz.1
  have h2 := hz.2
  rw [abs_div,abs_of_pos hn,div_right_comm] at h1 h2
  exact ⟨(div_le_div_iff_of_pos_right hn).mp h1,(div_le_div_iff_of_pos_right hn).mp h2⟩

theorem won_budget (S R : ℤ) (U V : List ℝ)
    (paid : (N:ℝ)^2*weights U ≤ (S:ℝ))
    (win : wins (S+R)=true)
    (total : certifiedMass ≤ weights (U++V)) :
    (R:ℝ) ≤ (N:ℝ)^2*weights V := by
  have a : S+R < gridBudget := of_decide_eq_true win
  have b : (S:ℝ)+(R:ℝ) < (gridBudget:ℝ) := by exact_mod_cast a
  have h := (div_le_iff₀ (sq_pos_of_pos (show (0:ℝ)<(N:ℝ) by norm_num [N]))).mp total
  simp only [weights,List.map_append,List.sum_append] at h paid ⊢
  nlinarith only [paid,h,b]

theorem paid_cap_rect (ext : RectangleSources) (a b X S : ℤ)
    {t v tail : List ℝ}
    (ha : a≤N) (hb : b≤N) (hab : 0<a+b) (hx : 0≤X)
    (ct : Coverable t (upperCap ((a:ℝ)/(N:ℝ))))
    (cv : Coverable v (lowerCap ((b:ℝ)/(N:ℝ))))
    (radii : ∀ r ∈ tail, 0≤r ∧ (N:ℝ)*r≤(X:ℝ))
    (paid : (N:ℝ)^2*weights (t++v)≤(S:ℝ))
    (total : certifiedMass≤weights ((t++v)++tail))
    (win : wins (S+rect (2*ucos (max 0 (max (-a) (-b)))) (a+b) X)=true) :
    Coverable (t++(v++tail)) unitDisk := by
  obtain ⟨hw,hw2⟩ := grid_width_bounds ha hb hab
  have hn : 0<(N:ℝ) := by norm_num [N]
  have rect := normalized_rect ext _ _ _ hw hab hx tail radii (won_budget _ _ _ _ paid win total)
  apply cap_rect_finish ct cv rect
  · push_cast
    rw [add_div]
  · have h : (0:ℝ) ≤ ((2*ucos (max 0 (max (-a) (-b))):ℤ):ℝ) := by exact_mod_cast hw.le
    positivity
  · simpa only [neg_div] using hw2

#print axioms paid_cap_rect
end OSP.Furedi
