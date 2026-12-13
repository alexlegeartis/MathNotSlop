import PaidCap

namespace OSP.Furedi

theorem Coverable.add_unused {rs S} (c : Coverable rs S) (extra : List ℝ) :
    Coverable (rs++extra) S :=
  (c.or (show Coverable extra (fun _ => False) from
    ⟨extra.map (fun r => ⟨(0,0),r⟩),
      by simp [List.map_map,Function.comp_def],by simp [CoveredBy]⟩)).mono (fun _ h => Or.inl h)

theorem weighted_add_one {N₀ r : ℝ} {S X : ℤ} {rs : List ℝ}
    (hn : 0≤N₀) (hr : 0≤r) (ch : N₀*r≤(X:ℝ))
    (h : N₀^2*weights rs≤(S:ℝ)) :
    N₀^2*weights (rs++[r])≤((S+X*X:ℤ):ℝ) := by
  have hp := mul_nonneg hn hr
  have d := mul_nonneg (sub_nonneg.mpr ch) (add_nonneg (hp.trans ch) hp)
  simp only [weights,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
    List.sum_nil,add_zero,Int.cast_add,Int.cast_mul] at h ⊢
  nlinarith only [d,h]

theorem paid_cap_shave (ext : RectangleSources) (a b X Y S : ℤ)
    {t v tail : List ℝ} {r : ℝ} (l : ℤ)
    (ha : a≤N) (hb : b≤N) (hab : 0<a+b) (hy : 0≤Y)
    (ct : Coverable t (upperCap ((a:ℝ)/(N:ℝ))))
    (cv : Coverable v (lowerCap ((b:ℝ)/(N:ℝ))))
    (hrad0 : 0≤r) (hrad : (l:ℝ)≤(N:ℝ)*r) (hu : (N:ℝ)*r≤(X:ℝ))
    (hln : 0≤l) (hl : a+b≤2*l)
    (radii : ∀ r ∈ tail, 0≤r ∧ (N:ℝ)*r≤(Y:ℝ))
    (paid : (N:ℝ)^2*weights (t++v)≤(S:ℝ))
    (total : certifiedMass≤weights ((t++v)++(r::tail))) :
    let w := 2*ucos (max 0 (max (-a) (-b)))
    let d := fsqrt (4*l^2-(a+b)*(a+b))
    d<w → wins (S+X*X+rect (w-d) (a+b) Y)=true →
    Coverable (t++(v++(r::tail))) unitDisk := by
  intro w d hd win
  have hn : 0<(N:ℝ) := by norm_num [N]
  obtain ⟨hw,hw2⟩ := grid_width_bounds ha hb hab
  obtain ⟨d0,diag₀⟩ := shave_lower l (a+b) ((N:ℝ)*r) hln hab.le hl hrad
  change 0≤(d:ℝ) at d0
  change (d:ℝ)*(d:ℝ)+((a+b:ℤ):ℝ)*((a+b:ℤ):ℝ) ≤ 4*((N:ℝ)*r)*((N:ℝ)*r) at diag₀
  have budget := weighted_add_one hn.le hrad0 hu paid
  have tot : certifiedMass≤weights (((t++v)++[r])++tail) := by simpa [List.append_assoc] using total
  have rt := normalized_rect ext (w-d) (a+b) Y (sub_pos.mpr hd) hab hy tail radii
    (won_budget _ _ _ _ budget win tot)
  have hc : Coverable tail (centeredRectangle ((w:ℝ)/(N:ℝ)-(d:ℝ)/(N:ℝ))
      (((a+b:ℤ):ℝ)/(N:ℝ))) := by simpa [sub_div] using rt
  have ww : 0≤(w:ℝ) := by exact_mod_cast hw.le
  have hhh : 0≤((a+b:ℤ):ℝ) := by exact_mod_cast hab.le
  have dd : (d:ℝ)≤(w:ℝ) := by exact_mod_cast hd.le
  have diag : ((d:ℝ)/(N:ℝ))*((d:ℝ)/(N:ℝ))+(((a+b:ℤ):ℝ)/(N:ℝ))*(((a+b:ℤ):ℝ)/(N:ℝ))
      ≤ 4*r*r := by
    field_simp
    nlinarith only [diag₀]
  have rc := shave_rect_finish (div_nonneg ww hn.le) (div_nonneg hhh hn.le)
    (div_nonneg d0 hn.le) (div_le_div_of_nonneg_right dd hn.le) diag hc
  apply cap_rect_finish ct cv rc
  · push_cast
    rw [add_div]
  · positivity
  · simpa only [neg_div] using hw2

#print axioms paid_cap_shave
end OSP.Furedi
