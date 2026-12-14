import GridAnchors
import Diamond
namespace OSP.HeilbronnRounding

theorem one_corner_positive {a b : ℝ} (ha : 0≤a) (hA : a≤1) (hb : 0≤b) (hB : b≤1)
    (h1 : 0<a+b) (h2 : a+b<2) : 0<a+b-2*a*b := by
  rcases lt_trichotomy a b with h|h|h
  · nlinarith only [h,mul_nonneg ha (sub_nonneg.mpr hB)]
  · subst b
    have H : 0<a*(1-a) := mul_pos (by linarith only [h1]) (by linarith only [h2])
    nlinarith only [H]
  · nlinarith only [h,mul_nonneg hb (sub_nonneg.mpr hA)]

theorem cross_pos_short {t v : ℝ} (h0 : 0≤t) (h4 : v≤4) (ht : t<v) (hv : v<t+2) :
    0<cross (onDiamond t) (onDiamond v) := by
  by_cases t1 : t≤1
  · by_cases v1 : v≤1
    · rw [diamond_side0 t t1,diamond_side0 v v1]
      unfold cross
      simp
      nlinarith only [ht]
    by_cases v2 : v≤2
    · rw [diamond_side0 t t1,diamond_side1 v (le_of_not_ge v1) v2]
      have H := one_corner_positive (a:=1-t) (b:=v-1) (by linarith only [t1])
        (by linarith only [h0]) (by linarith only [le_of_not_ge v1])
        (by linarith only [v2]) (by linarith only [ht]) (by linarith only [hv])
      unfold cross
      simp
      nlinarith only [H]
    · rw [diamond_side0 t t1,diamond_side2 v (le_of_not_ge v2)
        (by linarith only [hv,t1])]
      unfold cross
      simp
      nlinarith only [hv]
  by_cases t2 : t≤2
  · by_cases v2 : v≤2
    · rw [diamond_side1 t (le_of_not_ge t1) t2,diamond_side1 v
        (by linarith only [le_of_not_ge t1,ht]) v2]
      unfold cross
      simp
      nlinarith only [ht]
    by_cases v3 : v≤3
    · rw [diamond_side1 t (le_of_not_ge t1) t2,diamond_side2 v (le_of_not_ge v2) v3]
      have H := one_corner_positive (a:=2-t) (b:=v-2) (by linarith only [t2])
        (by linarith only [le_of_not_ge t1]) (by linarith only [le_of_not_ge v2])
        (by linarith only [v3]) (by linarith only [ht]) (by linarith only [hv])
      unfold cross
      simp
      nlinarith only [H]
    · rw [diamond_side1 t (le_of_not_ge t1) t2,diamond_side3 v (le_of_not_ge v3)]
      unfold cross
      simp
      nlinarith only [hv]
  by_cases t3 : t≤3
  · by_cases v3 : v≤3
    · rw [diamond_side2 t (le_of_not_ge t2) t3,diamond_side2 v
        (by linarith only [le_of_not_ge t2,ht]) v3]
      unfold cross
      simp
      nlinarith only [ht]
    · rw [diamond_side2 t (le_of_not_ge t2) t3,diamond_side3 v (le_of_not_ge v3)]
      have H := one_corner_positive (a:=3-t) (b:=v-3) (by linarith only [t3])
        (by linarith only [le_of_not_ge t2]) (by linarith only [le_of_not_ge v3])
        (by linarith only [h4]) (by linarith only [ht]) (by linarith only [hv])
      unfold cross
      simp
      nlinarith only [H]
  · rw [diamond_side3 t (le_of_not_ge t3),diamond_side3 v
      (by linarith only [le_of_not_ge t3,ht])]
    unfold cross
    simp
    nlinarith only [ht]

theorem diamond_half_turn {t : ℝ} (_h0 : 0≤t) (h2 : t≤2) :
    onDiamond (t+2) = (-(onDiamond t).1,-(onDiamond t).2) := by
  by_cases h1 : t≤1
  · rw [diamond_side0 t h1,diamond_side2 _ (by linarith) (by linarith)]
    apply Prod.ext <;> dsimp <;> ring
  · rw [diamond_side1 t (le_of_not_ge h1) h2,diamond_side3 _ (by linarith [le_of_not_ge h1])]
    apply Prod.ext <;> dsimp <;> ring

theorem cross_nonpos_long {t v : ℝ} (h0 : 0≤t) (h4 : v≤4) (hv : t+2≤v) :
    cross (onDiamond t) (onDiamond v)≤0 := by
  rcases eq_or_lt_of_le hv with h|h
  · rw [← h,diamond_half_turn h0 (by linarith)]
    unfold cross
    simp
    nlinarith
  · have h2 : t≤2 := by linarith
    by_cases E : v-2<t+2
    · have H := cross_pos_short (t:=t) (v:=v-2) h0 (by linarith) (by linarith) E
      have T := diamond_half_turn (t:=v-2) (by linarith) (by linarith)
      rw [show v-2+2=v by ring] at T
      rw [T]
      unfold cross at H ⊢
      simp
      linarith only [H]
    · have F : v=4 := by linarith only [le_of_not_gt E,h4,h0]
      have Z : t=0 := by linarith only [le_of_not_gt E,h4,h0]
      rw [F,Z]
      norm_num [onDiamond,dx,dy,ramp,max_def,cross]

#print axioms cross_pos_short
#print axioms diamond_half_turn
#print axioms cross_nonpos_long
end OSP.HeilbronnRounding
