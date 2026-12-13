import GridRounding

namespace OSP.Furedi

theorem upper_cap {x y u r : ℝ} (hdisk : x*x+y*y ≤ 1) (hu : 0 ≤ u)
    (hy : u ≤ y) (hu2 : u*u+r*r = 1) :
    x*x+(y-u)*(y-u) ≤ r*r := by
  have hc := mul_nonneg hu (sub_nonneg.mpr hy)
  nlinarith

theorem lower_cap {x y u r : ℝ} (hdisk : x*x+y*y ≤ 1) (hu : 0 ≤ u)
    (hy : y ≤ -u) (hu2 : u*u+r*r = 1) :
    x*x+(y+u)*(y+u) ≤ r*r := by
  have x0 := upper_cap (x:=x) (y:=-y) (u:=u) (r:=r) (by nlinarith) hu (by linarith) hu2
  nlinarith

theorem clipped_strip {x y a b : ℝ} (hdisk : x*x+y*y ≤ 1) (ha : y ≤ a) (hb : -b ≤ y) :
    x*x + (max 0 (max (-a) (-b)))^2 ≤ 1 := by
  rcases le_total (-a) (-b) with hab | hba
  · rw [max_eq_right hab]
    rcases le_total (-b) 0 with h | h
    · rw [max_eq_left h]; nlinarith [sq_nonneg y]
    · rw [max_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ y + -b by linarith)]
  · rw [max_eq_left hba]
    rcases le_total (-a) 0 with h | h
    · rw [max_eq_left h]; nlinarith [sq_nonneg y]
    · rw [max_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr (show -a ≤ -y by linarith))
        (show 0 ≤ -y + -a by linarith)]

theorem disk_shave {x y w h r : ℝ} (hx₁ : -w/2 ≤ x) (hx₂ : x ≤ w/2)
    (hy₁ : -h/2 ≤ y) (hy₂ : y ≤ h/2) (hw : 0 ≤ w) (hh : 0 ≤ h)
    (hr : w*w+h*h ≤ 4*r*r) : x*x+y*y ≤ r*r := by
  have hx := mul_nonneg (sub_nonneg.mpr hx₂) (show 0 ≤ w/2+x by linarith)
  have hy := mul_nonneg (sub_nonneg.mpr hy₂) (show 0 ≤ h/2+y by linarith)
  nlinarith

#print axioms upper_cap
#print axioms clipped_strip
#print axioms disk_shave

end OSP.Furedi
