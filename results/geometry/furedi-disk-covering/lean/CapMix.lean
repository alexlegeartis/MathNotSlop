import RectBudgets
import CapGeometry

namespace OSP.Furedi

theorem Coverable.shift {rs S} (c : Coverable rs S) (v : XY) :
    Coverable rs (fun x => S (x.1-v.1,x.2-v.2)) := by
  obtain ⟨ds,heq,hc⟩ := c
  let f : Disk → Disk := fun d => {d with center := (d.center.1+v.1,d.center.2+v.2)}
  refine ⟨ds.map f,by simpa [f,List.map_map,Function.comp_def] using heq,?_⟩
  intro x hx
  obtain ⟨d,hd,h⟩ := hc _ hx
  refine ⟨f d,List.mem_map_of_mem hd,?_⟩
  dsimp [sqdist,f] at h ⊢
  nlinarith only [h]

def upperCap (a : ℝ) (x : XY) : Prop := unitDisk x ∧ a ≤ x.2
def lowerCap (b : ℝ) (x : XY) : Prop := unitDisk x ∧ x.2 ≤ -b

/-- Dumitrescu–Jiang Lemma 2, two successive arc caps, for radii at most one. -/
def TwoCapSource : Prop :=
  ∀ r s : ℝ, 0 ≤ r → r ≤ 1 → 0 ≤ s → s ≤ 1 →
    Coverable [r,s] (upperCap (Real.sqrt (1-r^2)*Real.sqrt (1-s^2)-r*s))

theorem single_upper_cap (r : ℝ) (hr : r ≤ 1) (hr0 : 0 ≤ r) :
    Coverable [r] (upperCap (Real.sqrt (1-r^2))) := by
  let u := Real.sqrt (1-r^2)
  refine ⟨[⟨(0,u),r⟩],rfl,?_⟩
  intro x hx
  have hu := Real.sqrt_nonneg (1-r^2)
  have hv : 0 ≤ 1-r^2 := by
    have t := mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 1+r by linarith)
    nlinarith
  have he : u^2=1-r^2 := Real.sq_sqrt hv
  refine ⟨⟨(0,u),r⟩,by simp,?_⟩
  have c := upper_cap (x:=x.1) (y:=x.2) (u:=u) (r:=r)
    (by simpa [unitDisk,pow_two] using hx.1) hu hx.2 (by nlinarith)
  simpa [sqdist,pow_two] using c

theorem cap_reflect {rs b} (c : Coverable rs (upperCap b)) : Coverable rs (lowerCap b) := by
  have q := c.pull_rect 1 0 false false true (by norm_num)
  apply q.mono
  intro x hx
  refine ⟨?_,?_⟩
  · simpa [tr,flip,unitDisk] using hx.1
  · have hb := hx.2
    simpa [tr,flip] using (show b ≤ -x.2 by linarith)

theorem both_caps_finish {rs ts a b} (top : Coverable rs (upperCap a))
    (bot : Coverable ts (lowerCap b)) (hab : a+b≤0) :
    Coverable (rs++ts) unitDisk := by
  apply (top.or bot).mono
  intro x hx
  by_cases h : a≤x.2
  · exact Or.inl ⟨hx,h⟩
  · exact Or.inr ⟨hx,by linarith⟩

theorem cap_rect_finish {rs ts tail : List ℝ} {a b w h : ℝ}
    (top : Coverable rs (upperCap a)) (bot : Coverable ts (lowerCap b))
    (rect : Coverable tail (centeredRectangle w h))
    (hh : a+b≤h)
    (hw : 0≤w/2) (hw2 : 1-(max 0 (max (-a) (-b)))^2 ≤ (w/2)^2) :
    Coverable (rs++(ts++tail)) unitDisk := by
  have r := rect.shift (0,(a-b)/2)
  apply (top.or (bot.or r)).mono
  intro x hx
  by_cases htop : a≤x.2
  · exact Or.inl ⟨hx,htop⟩
  by_cases hbot : x.2≤ -b
  · exact Or.inr (Or.inl ⟨hx,hbot⟩)
  refine Or.inr (Or.inr ⟨?_,?_⟩)
  · have c := clipped_strip (x:=x.1) (y:=x.2) (a:=a) (b:=b)
      (by simpa [unitDisk,pow_two] using hx) (le_of_lt (lt_of_not_ge htop))
      (le_of_lt (lt_of_not_ge hbot))
    simp only [sub_zero]
    have hsq : x.1^2≤(w/2)^2 := by nlinarith
    have hf : |x.1|^2=x.1^2 := sq_abs _
    nlinarith [abs_nonneg x.1]
  · apply abs_le.mpr
    constructor <;> linarith

theorem single_box_cover {r w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h)
    (hn : w*w+h*h≤4*r*r) : Coverable [r] (centeredRectangle w h) := by
  refine ⟨[⟨(0,0),r⟩],rfl,?_⟩
  intro x hx
  obtain ⟨a,b⟩ := abs_le.mp hx.1
  obtain ⟨c,d⟩ := abs_le.mp hx.2
  refine ⟨⟨(0,0),r⟩,by simp,?_⟩
  have q := disk_shave (x:=x.1) (y:=x.2) (by linarith) b (by linarith) d hw hh hn
  simpa [sqdist,pow_two] using q

theorem shave_rect_finish {r w h d : ℝ} {tail : List ℝ}
    (hw : 0≤w) (hh : 0≤h) (hd : 0≤d) (hdw : d≤w)
    (diag : d*d+h*h≤4*r*r)
    (tailCover : Coverable tail (centeredRectangle (w-d) h)) :
    Coverable (r::tail) (centeredRectangle w h) := by
  have left := (single_box_cover hd hh diag).shift ((d-w)/2,0)
  have right := tailCover.shift (d/2,0)
  apply (left.or right).mono
  intro x hx
  obtain ⟨a,b⟩ := abs_le.mp hx.1
  by_cases c : x.1≤d-w/2
  · refine Or.inl ⟨?_,by simpa using hx.2⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine Or.inr ⟨?_,by simpa using hx.2⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms cap_rect_finish
#print axioms shave_rect_finish
end OSP.Furedi
