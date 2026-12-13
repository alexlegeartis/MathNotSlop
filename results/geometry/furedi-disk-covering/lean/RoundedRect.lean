import RectBudgets

namespace OSP.Furedi

theorem sqrt_two_upper : Real.sqrt (2:ℝ) ≤ (99:ℝ)/70 := by
  have hh := Real.sqrt_nonneg (2:ℝ)
  have he : (Real.sqrt (2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem rounded_rect_sorted (ext : RectangleSources) (w h x : ℤ)
    (hh : 0 < h) (hhw : h≤w) (hx : 0≤x)
    (rs : List ℝ) (hr : radiiBound rs x)
    (hcost : (rect w h x : ℝ) ≤ weights rs) :
    Coverable rs (centeredRectangle w h) := by
  let y := cdiv (99*x) 70
  let t := max h (cdiv (27*x) 25)
  let u := max h (cdiv (8*x) 3)
  let a := cdiv (w*(h+y)+h*min h y) 2
  let b := if 24*w≥25*h then cdiv (w*w+2*h*h) 4 else cdiv (195*w*w) 256
  let c := cdiv (195*t*max w t) 256
  let d := cdiv (61*u*max w u) 100
  have A : Arect (w:ℝ) (h:ℝ) (y:ℝ) ≤ (a:ℝ) := by
    have H := cdiv_real (w*(h+y)+h*min h y) 2 (by decide)
    simpa [Arect,a,Int.cast_add,Int.cast_mul,Int.cast_min] using H
  have B : Brect (w:ℝ) (h:ℝ) ≤ (b:ℝ) := by
    unfold Brect b
    by_cases g : 24*w≥25*h
    · have h' : (25:ℝ)*(h:ℝ)≤24*(w:ℝ) := by exact_mod_cast g
      rw [if_pos g,if_pos h']
      simpa [Int.cast_add,Int.cast_mul] using cdiv_real (w*w+2*h*h) 4 (by decide)
    · have h' : ¬ (25:ℝ)*(h:ℝ)≤24*(w:ℝ) := by exact_mod_cast g
      rw [if_neg g,if_neg h']
      have z := cdiv_real (195*w*w) 256 (by decide)
      push_cast at z
      nlinarith only [z]
  have C : Crect (w:ℝ) (t:ℝ) ≤ (c:ℝ) := by
    have z := cdiv_real (195*t*max w t) 256 (by decide)
    push_cast at z
    unfold Crect c
    nlinarith only [z]
  have E : Drect (w:ℝ) (u:ℝ) ≤ (d:ℝ) := by
    have z := cdiv_real (61*u*max w u) 100 (by decide)
    push_cast at z
    unfold Drect d
    nlinarith only [z]
  have hcost' : min (min (a:ℝ) (b:ℝ)) (min (c:ℝ) (d:ℝ)) ≤ weights rs := by
    simpa only [rect,max_eq_left hhw,min_eq_right hhw,a,b,c,d,y,t,u,Int.cast_min] using hcost
  have hy : Real.sqrt 2*(x:ℝ) ≤ (y:ℝ) := by
    have hx' : 0≤(x:ℝ) := by exact_mod_cast hx
    have z := cdiv_real (99*x) 70 (by decide)
    push_cast at z
    have g := mul_le_mul_of_nonneg_right sqrt_two_upper hx'
    dsimp [y]
    linarith
  have ht : (h:ℝ)≤(t:ℝ) := by exact_mod_cast (le_max_left h (cdiv (27*x) 25))
  have hu : (h:ℝ)≤(u:ℝ) := by exact_mod_cast (le_max_left h (cdiv (8*x) 3))
  have htx : (27:ℝ)/25*(x:ℝ)≤(t:ℝ) := by
    have z := cdiv_real (27*x) 25 (by decide)
    have g : (cdiv (27*x) 25 : ℝ)≤(t:ℝ) := by exact_mod_cast (le_max_right h (cdiv (27*x) 25))
    push_cast at z
    linarith
  have hux : (8:ℝ)/3*(x:ℝ)≤(u:ℝ) := by
    have z := cdiv_real (8*x) 3 (by decide)
    have g : (cdiv (8*x) 3 : ℝ)≤(u:ℝ) := by exact_mod_cast (le_max_right h (cdiv (8*x) 3))
    push_cast at z
    linarith
  exact four_rectangle_choices ext w h x y t u rs (by exact_mod_cast hh)
    (by exact_mod_cast hhw) hy ht htx hu hux hr ((min_le_min (min_le_min A B) (min_le_min C E)).trans hcost')

theorem rounded_rect_cover (ext : RectangleSources) (w h x : ℤ)
    (hw : 0<w) (hh : 0<h) (hx : 0≤x) (rs : List ℝ) (hr : radiiBound rs x)
    (cost : (rect w h x : ℝ) ≤ weights rs) :
    Coverable rs (centeredRectangle w h) := by
  rcases le_total h w with e|e
  · exact rounded_rect_sorted ext w h x hh e hx rs hr cost
  · have eq : rect w h x = rect h w x := by simp [rect, max_comm, min_comm]
    exact rectangle_swap (rounded_rect_sorted ext h w x hw e hx rs hr (eq ▸ cost))

#print axioms rounded_rect_cover
end OSP.Furedi
