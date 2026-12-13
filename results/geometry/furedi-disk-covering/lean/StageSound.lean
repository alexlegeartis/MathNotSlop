import CapPackets

namespace OSP.Furedi

def stageBoxWidth (a b : ℤ) := 2*ucos (max 0 (max (-a) (-b)))

theorem direct_caps_grid {t v tail : List ℝ} {a b : ℤ}
    (ct : Coverable t (upperCap ((a:ℝ)/(N:ℝ))))
    (cv : Coverable v (lowerCap ((b:ℝ)/(N:ℝ))))
    (hab : a+b≤0) : Coverable (t++(v++tail)) unitDisk := by
  have ab : (a:ℝ)+(b:ℝ)≤0 := by exact_mod_cast hab
  have h : (a:ℝ)/(N:ℝ)+(b:ℝ)/(N:ℝ)≤0 := by
    rw [←add_div]
    exact div_nonpos_of_nonpos_of_nonneg ab gridNpos.le
  simpa [List.append_assoc] using (both_caps_finish ct cv h).add_unused tail

theorem direct_shave_grid {t v tail : List ℝ} {a b l : ℤ} {r : ℝ}
    (ha : a≤N) (hb : b≤N) (hh : 0<a+b) (hl0 : 0≤l) (hl : a+b≤2*l)
    (ct : Coverable t (upperCap ((a:ℝ)/(N:ℝ))))
    (cv : Coverable v (lowerCap ((b:ℝ)/(N:ℝ))))
    (hr : (l:ℝ)≤(N:ℝ)*r)
    (hd : stageBoxWidth a b ≤ fsqrt (4*l^2-(a+b)*(a+b))) :
    Coverable (t++(v++(r::tail))) unitDisk := by
  let W := stageBoxWidth a b
  let D := fsqrt (4*l^2-(a+b)*(a+b))
  obtain ⟨hw,hw2⟩ := grid_width_bounds ha hb hh
  obtain ⟨d0,diag₀⟩ := shave_lower l (a+b) ((N:ℝ)*r) hl0 hh.le hl hr
  have hn := gridNpos
  have w0 : 0≤(W:ℝ) := by exact_mod_cast hw.le
  have wd : (W:ℝ)≤(D:ℝ) := by exact_mod_cast hd
  change 0≤(D:ℝ) at d0
  change (D:ℝ)*(D:ℝ)+((a+b:ℤ):ℝ)*((a+b:ℤ):ℝ) ≤ 4*((N:ℝ)*r)*((N:ℝ)*r) at diag₀
  have e := mul_nonneg (sub_nonneg.mpr wd) (add_nonneg d0 w0)
  have diag : ((W:ℝ)/(N:ℝ))*((W:ℝ)/(N:ℝ))+(((a+b:ℤ):ℝ)/(N:ℝ))*(((a+b:ℤ):ℝ)/(N:ℝ))
      ≤ 4*r*r := by
    field_simp
    nlinarith only [diag₀,e]
  have h0r : (0:ℝ)≤((a+b:ℤ):ℝ) := by exact_mod_cast hh.le
  have sq := single_box_cover (div_nonneg w0 hn.le) (div_nonneg h0r hn.le) diag
  have rc : Coverable (r::tail) (centeredRectangle ((W:ℝ)/(N:ℝ)) (((a+b:ℤ):ℝ)/(N:ℝ))) :=
    by simpa using sq.add_unused tail
  apply cap_rect_finish ct cv rc
  · push_cast
    rw [add_div]
  · positivity
  · simpa only [W, stageBoxWidth, neg_div] using hw2

def capStage (a b x y l S : ℤ) (allowShave : Bool) : Bool :=
  let h := a+b
  let w := stageBoxWidth a b
  decide (h≤0) || wins (S+rect w h x) ||
    (allowShave && decide (h≤2*l) &&
      let d := fsqrt (4*l^2-h*h)
      (decide (w≤d) || (decide (0<d) && wins (S+x*x+rect (w-d) h y))))

theorem capStage_next_sound (ext : RectangleSources) (a b x y l S : ℤ)
    {t v tail : List ℝ} {r : ℝ}
    (ha : a≤N) (hb : b≤N) (h0 : 0≤l) (hx : 0≤x) (hy : 0≤y)
    (ct : Coverable t (upperCap ((a:ℝ)/(N:ℝ))))
    (cv : Coverable v (lowerCap ((b:ℝ)/(N:ℝ))))
    (hr : 0≤r) (hl : (l:ℝ)≤(N:ℝ)*r) (hru : (N:ℝ)*r≤(x:ℝ))
    (bounds : ∀ s ∈ r::tail, 0≤s ∧ (N:ℝ)*s≤(x:ℝ))
    (bounds' : ∀ s ∈ tail, 0≤s ∧ (N:ℝ)*s≤(y:ℝ))
    (paid : (N:ℝ)^2*weights (t++v)≤(S:ℝ))
    (total : certifiedMass≤weights ((t++v)++(r::tail)))
    (hit : capStage a b x y l S true = true) :
    Coverable (t++(v++(r::tail))) unitDisk := by
  simp [capStage] at hit
  by_cases hh : a+b≤0
  · exact direct_caps_grid ct cv hh
  have hp := lt_of_not_ge hh
  rcases hit with (h|h)|⟨hs,hd|⟨pd,hp'⟩⟩
  · exact False.elim (hh h)
  · exact paid_cap_rect ext a b x S ha hb hp hx ct cv bounds paid total h
  · exact direct_shave_grid ha hb hp h0 hs ct cv hl hd
  · by_cases hd : stageBoxWidth a b ≤ fsqrt (4*l^2-(a+b)*(a+b))
    · exact direct_shave_grid ha hb hp h0 hs ct cv hl hd
    · exact paid_cap_shave ext a b x y S l ha hb hp hy ct cv hr hl hru h0 hs bounds' paid total
        (lt_of_not_ge hd) hp'

theorem capStage_final_sound (ext : RectangleSources) (a b x y l S : ℤ)
    {t v tail : List ℝ}
    (ha : a≤N) (hb : b≤N) (hx : 0≤x)
    (ct : Coverable t (upperCap ((a:ℝ)/(N:ℝ))))
    (cv : Coverable v (lowerCap ((b:ℝ)/(N:ℝ))))
    (bounds : ∀ s ∈ tail, 0≤s ∧ (N:ℝ)*s≤(x:ℝ))
    (paid : (N:ℝ)^2*weights (t++v)≤(S:ℝ))
    (total : certifiedMass≤weights ((t++v)++tail))
    (hit : capStage a b x y l S false = true) :
    Coverable (t++(v++tail)) unitDisk := by
  simp [capStage] at hit
  rcases hit with h|h
  · exact direct_caps_grid ct cv h
  · by_cases hh : a+b≤0
    · exact direct_caps_grid ct cv hh
    · exact paid_cap_rect ext a b x S ha hb (lt_of_not_ge hh) hx ct cv bounds paid total h

#print axioms capStage_next_sound
#print axioms capStage_final_sound
end OSP.Furedi
