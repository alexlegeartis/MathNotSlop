import Core
namespace Kolyada
noncomputable section

theorem d2_S_exp (h x : ℝ) :
    d2 S h x = (d2 Q h (x+3)-2*d2 Q h (x+2)+d2 Q h (x+1)-d2 Q h (x-1)+2*d2 Q h (x-2)-d2 Q h (x-3))/6 := by
  unfold d2 S
  ring_nf

theorem d3_S_exp (h x : ℝ) :
    d3 S h x = (d3 Q h (x+3)-2*d3 Q h (x+2)+d3 Q h (x+1)-d3 Q h (x-1)+2*d3 Q h (x-2)-d3 Q h (x-3))/6 := by
  unfold d3 S
  ring_nf

theorem dif_left {k : ℕ} {h x : ℝ} (hk : k=2 ∨ k=3) (hh : 0 ≤ h)
    (hx : x+(k:ℝ)*h ≤ -3) : dif k S h x = 0 := by
  rcases hk with rfl|rfl
  · simp [dif,d2]
    norm_num at hx
    rw [S_left hx,S_left (by linarith),S_left (by linarith)]
    ring
  · simp only [dif, if_neg (by decide : (3:ℕ) ≠ 2),d3]
    norm_num at hx
    rw [S_left hx,S_left (by linarith),S_left (by linarith),S_left (by linarith)]
    ring

theorem dif_right {k : ℕ} {h x : ℝ} (hk : k=2 ∨ k=3) (hh : 0 ≤ h)
    (hx : 3 ≤ x) : dif k S h x = 0 := by
  rcases hk with rfl|rfl
  · simp [dif,d2]
    rw [S_right (by linarith),S_right (by linarith),S_right hx]
    ring
  · simp only [dif, if_neg (by decide : (3:ℕ) ≠ 2),d3]
    rw [S_right (by linarith),S_right (by linarith),S_right (by linarith),S_right hx]
    ring

theorem d2_S_small {h x : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) : |d2 S h x| ≤ 100*h^2 := by
  by_cases hx : 3 ≤ x
  · have := dif_right (k:=2) (h:=h) (Or.inl rfl) hh.le hx
    simp [dif] at this
    rw [this]; norm_num; positivity
  rw [d2_S_exp]
  have h1 := abs_le.mp (d2_Q hh hh1 (x:=x+3) (by linarith))
  have h2 := abs_le.mp (d2_Q hh hh1 (x:=x+2) (by linarith))
  have h3 := abs_le.mp (d2_Q hh hh1 (x:=x+1) (by linarith))
  have h4 := abs_le.mp (d2_Q hh hh1 (x:=x-1) (by linarith))
  have h5 := abs_le.mp (d2_Q hh hh1 (x:=x-2) (by linarith))
  have h6 := abs_le.mp (d2_Q hh hh1 (x:=x-3) (by linarith))
  rw [abs_le]
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,sq_nonneg h]

theorem d3_S_small {h x : ℝ} (hh : 0 < h) : |d3 S h x| ≤ 100*h^3 := by
  rw [d3_S_exp]
  have h1 := abs_le.mp (d3_Q hh (x:=x+3))
  have h2 := abs_le.mp (d3_Q hh (x:=x+2))
  have h3 := abs_le.mp (d3_Q hh (x:=x+1))
  have h4 := abs_le.mp (d3_Q hh (x:=x-1))
  have h5 := abs_le.mp (d3_Q hh (x:=x-2))
  have h6 := abs_le.mp (d3_Q hh (x:=x-3))
  rw [abs_le]
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,pow_nonneg hh.le 3]

theorem dif_bound {k : ℕ} (hk : k=2 ∨ k=3) (h x : ℝ) : |dif k S h x| ≤ 100 := by
  rcases hk with rfl|rfl
  · simp [dif,d2,abs_le]
    have h1 := S_range (x+2*h)
    have h2 := S_range (x+h)
    have h3 := S_range x
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]
  · simp only [dif, if_neg (by decide : (3:ℕ) ≠ 2),d3,abs_le]
    have h1 := S_range (x+3*h)
    have h2 := S_range (x+2*h)
    have h3 := S_range (x+h)
    have h4 := S_range x
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]

theorem dif_small {k : ℕ} (hk : k=2 ∨ k=3) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (x : ℝ) :
    |dif k S h x| ≤ 100*h^k := by
  rcases hk with rfl|rfl
  · simpa [dif] using d2_S_small (x:=x) hh hh1
  · simpa [dif] using d3_S_small (x:=x) hh

def atom (a r c : ℝ) (x : ℝ) := a*r*S ((x-c)/r)

theorem atom_dif (k : ℕ) (a r c h x : ℝ) :
    dif k (atom a r c) h x = a*r*dif k S (h/r) ((x-c)/r) := by
  by_cases hk : k=2
  · simp [dif,hk,d2,atom]
    rw [show (x+2*h-c)/r = (x-c)/r+2*(h/r) by ring,
        show (x+h-c)/r = (x-c)/r+h/r by ring]
    ring
  · simp only [dif,hk,if_false,d3,atom]
    rw [show (x+3*h-c)/r = (x-c)/r+3*(h/r) by ring,
        show (x+2*h-c)/r = (x-c)/r+2*(h/r) by ring,
        show (x+h-c)/r = (x-c)/r+h/r by ring]
    ring

theorem atom_cont (a r c : ℝ) : Continuous (atom a r c) := by
  unfold atom
  exact continuous_const.mul (S_cont.comp (by fun_prop))

theorem atom_vanish {k : ℕ} (hk : k=2 ∨ k=3) {r h x c : ℝ} (hr : 0 < r) (hh : 0 < h)
    (a : ℝ) (hx : x < c-3*r-(k:ℝ)*h ∨ c+3*r < x) :
    dif k (atom a r c) h x = 0 := by
  rw [atom_dif]
  rcases hx with hx|hx
  · have hleft : (x-c)/r+(k:ℝ)*(h/r) ≤ -3 := by
      rw [← mul_div_assoc, ← add_div]
      apply (div_le_iff₀ hr).2
      linarith
    rw [dif_left hk (div_nonneg hh.le hr.le) hleft, mul_zero]
  · have hright : 3 ≤ (x-c)/r := (le_div_iff₀ hr).2 (by linarith)
    rw [dif_right hk (div_nonneg hh.le hr.le) hright,mul_zero]

theorem atom_point {k : ℕ} (hk : k=2 ∨ k=3) {a r h : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hh : 0 < h) (c x : ℝ) :
    |dif k (atom a r c) h x| ≤ 100*a*r*(if h ≤ r then (h/r)^k else 1) := by
  rw [atom_dif,abs_mul,abs_mul,abs_of_nonneg ha,abs_of_pos hr]
  by_cases hle : h ≤ r
  · rw [if_pos hle]
    have hbound := dif_small hk (div_pos hh hr) ((div_le_iff₀ hr).2 (by simpa using hle)) ((x-c)/r)
    calc
      a*r*|dif k S (h/r) ((x-c)/r)| ≤ a*r*(100*(h/r)^k) :=
        mul_le_mul_of_nonneg_left hbound (mul_nonneg ha hr.le)
      _ = _ := by ring
  · rw [if_neg hle]
    calc
      a*r*|dif k S (h/r) ((x-c)/r)| ≤ a*r*100 := mul_le_mul_of_nonneg_left (dif_bound hk _ _) (mul_nonneg ha hr.le)
      _ = _ := by ring

end
end Kolyada
