import GridAnnulus

namespace OSP.Furedi

def centeredRectangle (w h : ℝ) (x : XY) : Prop :=
  |x.1| ≤ w/2 ∧ |x.2| ≤ h/2

def weights (rs : List ℝ) : ℝ := (rs.map (·^2)).sum

def radiiBound (rs : List ℝ) (r : ℝ) : Prop := ∀ a ∈ rs, 0 ≤ a ∧ a ≤ r

/-- External results for rectangles, in coordinates centered at the origin. -/
structure RectangleSources : Prop where
  januszewski : ∀ (w h x y : ℝ) (rs : List ℝ),
    0 < h → h ≤ w → Real.sqrt 2*x ≤ y → radiiBound rs x →
    (w*(h+y)+h*min h y)/2 ≤ weights rs → Coverable rs (centeredRectangle w h)
  long : ∀ (w h : ℝ) (rs : List ℝ),
    0 < h → 25*h ≤ 24*w → (∀ r ∈ rs, 0 ≤ r) →
    (w*w+2*h*h)/4 ≤ weights rs → Coverable rs (centeredRectangle w h)
  square : ∀ (w : ℝ) (rs : List ℝ), 0 < w → (∀ r ∈ rs, 0 ≤ r) →
    (195:ℝ)/256*w*w ≤ weights rs → Coverable rs (centeredRectangle w w)
  moderate : ∀ (w h : ℝ) (rs : List ℝ), 0 < h → h ≤ w →
    radiiBound rs ((25:ℝ)/27*h) → (195:ℝ)/256*w*h ≤ weights rs →
    Coverable rs (centeredRectangle w h)
  small : ∀ (w h : ℝ) (rs : List ℝ), 0 < h → h ≤ w →
    radiiBound rs ((3:ℝ)/8*h) → (61:ℝ)/100*w*h ≤ weights rs →
    Coverable rs (centeredRectangle w h)

theorem rectangle_enlarge {w h a b : ℝ} {rs : List ℝ}
    (c : Coverable rs (centeredRectangle a b)) (hw : w≤a) (hh : h≤b) :
    Coverable rs (centeredRectangle w h) :=
  c.mono fun _ hx => ⟨le_trans hx.1 (by linarith),le_trans hx.2 (by linarith)⟩

theorem rectangle_swap {w h : ℝ} {rs : List ℝ}
    (c : Coverable rs (centeredRectangle w h)) :
    Coverable rs (centeredRectangle h w) := by
  have t := c.pull_rect 1 0 true false false (by norm_num)
  apply t.mono
  intro x hx
  simpa [centeredRectangle,tr,flip] using And.intro hx.2 hx.1

noncomputable def Arect (w h y : ℝ) := (w*(h+y)+h*min h y)/2
noncomputable def Brect (w h : ℝ) := if 25*h ≤ 24*w then (w*w+2*h*h)/4 else (195:ℝ)/256*w*w
noncomputable def Crect (w t : ℝ) := (195:ℝ)/256*t*max w t
noncomputable def Drect (w t : ℝ) := (61:ℝ)/100*t*max w t

theorem four_rectangle_choices (external : RectangleSources) (w h x y t u : ℝ) (rs : List ℝ)
    (hh : 0 < h) (hhw : h ≤ w) (hy : Real.sqrt 2*x ≤ y)
    (ht : h≤t) (htx : (27:ℝ)/25*x ≤ t)
    (hu : h≤u) (hux : (8:ℝ)/3*x ≤ u)
    (bound : radiiBound rs x)
    (hcost : min (min (Arect w h y) (Brect w h)) (min (Crect w t) (Drect w u))
      ≤ weights rs) : Coverable rs (centeredRectangle w h) := by
  rcases min_le_iff.mp hcost with ha | hb
  · rcases min_le_iff.mp ha with c | c
    · exact external.januszewski w h x y rs hh hhw hy bound c
    · unfold Brect at c
      split at c
      · rename_i hratio
        exact external.long w h rs hh hratio (fun a ha => (bound a ha).1) c
      · exact rectangle_enlarge (external.square w rs (hh.trans_le hhw)
          (fun a ha => (bound a ha).1) c) le_rfl hhw
  · rcases min_le_iff.mp hb with c | d
    · have r : radiiBound rs ((25:ℝ)/27*t) := by
        intro a ha
        rcases bound a ha with ⟨h0,h1⟩
        exact ⟨h0, by linarith⟩
      have c₀ : (195:ℝ)/256*max w t*t ≤ weights rs := by simpa [Crect,mul_right_comm] using c
      exact rectangle_enlarge (external.moderate (max w t) t rs (hh.trans_le ht)
        (le_max_right _ _) r c₀) (le_max_left _ _) ht
    · have r : radiiBound rs ((3:ℝ)/8*u) := by
        intro a ha
        rcases bound a ha with ⟨h0,h1⟩
        exact ⟨h0, by linarith⟩
      have c₀ : (61:ℝ)/100*max w u*u ≤ weights rs := by simpa [Drect,mul_right_comm] using d
      exact rectangle_enlarge (external.small (max w u) u rs (hh.trans_le hu)
        (le_max_right _ _) r c₀) (le_max_left _ _) hu

#print axioms four_rectangle_choices
end OSP.Furedi
