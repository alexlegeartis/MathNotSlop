import Polys
import CosBounds
namespace BN

noncomputable def G (u : ℝ) : ℝ := 11264*u^5-25344*u^4+19712*u^3-6160*u^2+660*u-11

noncomputable def bern5 (b₀ b₁ b₂ b₃ b₄ b₅ t : ℝ) : ℝ :=
    b₀*(1-t)^5+b₁*(5*t*(1-t)^4)+b₂*(10*t^2*(1-t)^3)+
      b₃*(10*t^3*(1-t)^2)+b₄*(5*t^4*(1-t))+b₅*t^5

theorem bern5_bound (b₀ b₁ b₂ b₃ b₄ b₅ t M : ℝ)
    (ht0 : 0≤t) (ht1 : t≤1)
    (h₀ : |b₀|≤M) (h₁ : |b₁|≤M) (h₂ : |b₂|≤M)
    (h₃ : |b₃|≤M) (h₄ : |b₄|≤M) (h₅ : |b₅|≤M) :
    |bern5 b₀ b₁ b₂ b₃ b₄ b₅ t|≤M := by
  have ht' : 0≤1-t := by linarith
  let w₀ := (1-t)^5
  let w₁ := 5*t*(1-t)^4
  let w₂ := 10*t^2*(1-t)^3
  let w₃ := 10*t^3*(1-t)^2
  let w₄ := 5*t^4*(1-t)
  let w₅ := t^5
  have hw₀ : 0≤w₀ := by dsimp [w₀]; positivity
  have hw₁ : 0≤w₁ := by dsimp [w₁]; positivity
  have hw₂ : 0≤w₂ := by dsimp [w₂]; positivity
  have hw₃ : 0≤w₃ := by dsimp [w₃]; positivity
  have hw₄ : 0≤w₄ := by dsimp [w₄]; positivity
  have hw₅ : 0≤w₅ := by dsimp [w₅]; positivity
  have hs : w₀+w₁+w₂+w₃+w₄+w₅=1 := by dsimp [w₀,w₁,w₂,w₃,w₄,w₅]; ring
  obtain ⟨hl₀,hr₀⟩ := abs_le.mp h₀
  obtain ⟨hl₁,hr₁⟩ := abs_le.mp h₁
  obtain ⟨hl₂,hr₂⟩ := abs_le.mp h₂
  obtain ⟨hl₃,hr₃⟩ := abs_le.mp h₃
  obtain ⟨hl₄,hr₄⟩ := abs_le.mp h₄
  obtain ⟨hl₅,hr₅⟩ := abs_le.mp h₅
  apply abs_le.mpr
  change -M≤b₀*w₀+b₁*w₁+b₂*w₂+b₃*w₃+b₄*w₄+b₅*w₅ ∧
    b₀*w₀+b₁*w₁+b₂*w₂+b₃*w₃+b₄*w₄+b₅*w₅≤M
  have hsum : M*(w₀+w₁+w₂+w₃+w₄+w₅)=M := by rw [hs,mul_one]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hl₀ hw₀,mul_le_mul_of_nonneg_right hl₁ hw₁,
      mul_le_mul_of_nonneg_right hl₂ hw₂,mul_le_mul_of_nonneg_right hl₃ hw₃,
      mul_le_mul_of_nonneg_right hl₄ hw₄,mul_le_mul_of_nonneg_right hl₅ hw₅]
  · linarith [mul_le_mul_of_nonneg_right hr₀ hw₀,mul_le_mul_of_nonneg_right hr₁ hw₁,
      mul_le_mul_of_nonneg_right hr₂ hw₂,mul_le_mul_of_nonneg_right hr₃ hw₃,
      mul_le_mul_of_nonneg_right hr₄ hw₄,mul_le_mul_of_nonneg_right hr₅ hw₅]

theorem G_bound_21 (u : ℝ) (hl : (21/50 : ℝ)≤u) (hh : u≤(11/25 : ℝ)) :
    |G u|≤(1691/100 : ℝ) := by
  let t := 50*u-21
  have ht₀ : 0≤t := by dsimp [t]; linarith
  have ht₁ : t≤1 := by dsimp [t]; linarith
  have he : G u=bern5 (-13857173/9765625 : ℝ) (-7648091/9765625 : ℝ) (-1361547/9765625 : ℝ) (4979051/9765625 : ℝ) (11349767/9765625 : ℝ) (17726489/9765625 : ℝ) t := by dsimp [G,bern5,t]; ring
  rw [he]
  exact bern5_bound _ _ _ _ _ _ t _ ht₀ ht₁ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem G_bound_22 (u : ℝ) (hl : (11/25 : ℝ)≤u) (hh : u≤(23/50 : ℝ)) :
    |G u|≤(1691/100 : ℝ) := by
  let t := 50*u-22
  have ht₀ : 0≤t := by dsimp [t]; linarith
  have ht₁ : t≤1 := by dsimp [t]; linarith
  have he : G u=bern5 (17726489/9765625 : ℝ) (24103211/9765625 : ℝ) (30485939/9765625 : ℝ) (36850561/9765625 : ℝ) (43172789/9765625 : ℝ) (49428511/9765625 : ℝ) t := by dsimp [G,bern5,t]; ring
  rw [he]
  exact bern5_bound _ _ _ _ _ _ t _ ht₀ ht₁ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem G_bound_23 (u : ℝ) (hl : (23/50 : ℝ)≤u) (hh : u≤(12/25 : ℝ)) :
    |G u|≤(1691/100 : ℝ) := by
  let t := 50*u-23
  have ht₀ : 0≤t := by dsimp [t]; linarith
  have ht₁ : t≤1 := by dsimp [t]; linarith
  have he : G u=bern5 (49428511/9765625 : ℝ) (55684233/9765625 : ℝ) (61873449/9765625 : ℝ) (67972047/9765625 : ℝ) (73956091/9765625 : ℝ) (79802173/9765625 : ℝ) t := by dsimp [G,bern5,t]; ring
  rw [he]
  exact bern5_bound _ _ _ _ _ _ t _ ht₀ ht₁ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem G_bound_24 (u : ℝ) (hl : (12/25 : ℝ)≤u) (hh : u≤(1/2 : ℝ)) :
    |G u|≤(1691/100 : ℝ) := by
  let t := 50*u-24
  have ht₀ : 0≤t := by dsimp [t]; linarith
  have ht₁ : t≤1 := by dsimp [t]; linarith
  have he : G u=bern5 (79802173/9765625 : ℝ) (17129651/1953125 : ℝ) (730851/78125 : ℝ) (31009/3125 : ℝ) (1309/125 : ℝ) (11/1 : ℝ) t := by dsimp [G,bern5,t]; ring
  rw [he]
  exact bern5_bound _ _ _ _ _ _ t _ ht₀ ht₁ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem G_bound_25 (u : ℝ) (hl : (1/2 : ℝ)≤u) (hh : u≤(13/25 : ℝ)) :
    |G u|≤(1691/100 : ℝ) := by
  let t := 50*u-25
  have ht₀ : 0≤t := by dsimp [t]; linarith
  have ht₁ : t≤1 := by dsimp [t]; linarith
  have he : G u=bern5 (11/1 : ℝ) (1441/125 : ℝ) (37609/3125 : ℝ) (977999/78125 : ℝ) (25344451/1953125 : ℝ) (130925377/9765625 : ℝ) t := by dsimp [G,bern5,t]; ring
  rw [he]
  exact bern5_bound _ _ _ _ _ _ t _ ht₀ ht₁ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem G_bound_26 (u : ℝ) (hl : (13/25 : ℝ)≤u) (hh : u≤(27/50 : ℝ)) :
    |G u|≤(1691/100 : ℝ) := by
  let t := 50*u-26
  have ht₀ : 0≤t := by dsimp [t]; linarith
  have ht₁ : t≤1 := by dsimp [t]; linarith
  have he : G u=bern5 (130925377/9765625 : ℝ) (135128499/9765625 : ℝ) (139062363/9765625 : ℝ) (142707081/9765625 : ℝ) (146043997/9765625 : ℝ) (149056039/9765625 : ℝ) t := by dsimp [G,bern5,t]; ring
  rw [he]
  exact bern5_bound _ _ _ _ _ _ t _ ht₀ ht₁ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem G_bound_27 (u : ℝ) (hl : (27/50 : ℝ)≤u) (hh : u≤(14/25 : ℝ)) :
    |G u|≤(1691/100 : ℝ) := by
  let t := 50*u-27
  have ht₀ : 0≤t := by dsimp [t]; linarith
  have ht₁ : t≤1 := by dsimp [t]; linarith
  have he : G u=bern5 (149056039/9765625 : ℝ) (152068081/9765625 : ℝ) (154755249/9765625 : ℝ) (157100471/9765625 : ℝ) (159088259/9765625 : ℝ) (160705061/9765625 : ℝ) t := by dsimp [G,bern5,t]; ring
  rw [he]
  exact bern5_bound _ _ _ _ _ _ t _ ht₀ ht₁ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem G_bound_28 (u : ℝ) (hl : (14/25 : ℝ)≤u) (hh : u≤(29/50 : ℝ)) :
    |G u|≤(1691/100 : ℝ) := by
  let t := 50*u-28
  have ht₀ : 0≤t := by dsimp [t]; linarith
  have ht₁ : t≤1 := by dsimp [t]; linarith
  have he : G u=bern5 (160705061/9765625 : ℝ) (162321863/9765625 : ℝ) (163567679/9765625 : ℝ) (164428957/9765625 : ℝ) (164894081/9765625 : ℝ) (164953723/9765625 : ℝ) t := by dsimp [G,bern5,t]; ring
  rw [he]
  exact bern5_bound _ _ _ _ _ _ t _ ht₀ ht₁ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem G_bound_29 (u : ℝ) (hl : (29/50 : ℝ)≤u) (hh : u≤(3/5 : ℝ)) :
    |G u|≤(1691/100 : ℝ) := by
  let t := 50*u-29
  have ht₀ : 0≤t := by dsimp [t]; linarith
  have ht₁ : t≤1 := by dsimp [t]; linarith
  have he : G u=bern5 (164953723/9765625 : ℝ) (33002673/1953125 : ℝ) (6586701/390625 : ℝ) (262251/15625 : ℝ) (260359/15625 : ℝ) (51557/3125 : ℝ) t := by dsimp [G,bern5,t]; ring
  rw [he]
  exact bern5_bound _ _ _ _ _ _ t _ ht₀ ht₁ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem G_bound_30 (u : ℝ) (hl : (3/5 : ℝ)≤u) (hh : u≤(31/50 : ℝ)) :
    |G u|≤(1691/100 : ℝ) := by
  let t := 50*u-30
  have ht₀ : 0≤t := by dsimp [t]; linarith
  have ht₁ : t≤1 := by dsimp [t]; linarith
  have he : G u=bern5 (51557/3125 : ℝ) (255211/15625 : ℝ) (50391/3125 : ℝ) (6200249/390625 : ℝ) (30421633/1953125 : ℝ) (148778927/9765625 : ℝ) t := by dsimp [G,bern5,t]; ring
  rw [he]
  exact bern5_bound _ _ _ _ _ _ t _ ht₀ ht₁ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem G_bound_31 (u : ℝ) (hl : (31/50 : ℝ)≤u) (hh : u≤(16/25 : ℝ)) :
    |G u|≤(1691/100 : ℝ) := by
  let t := 50*u-31
  have ht₀ : 0≤t := by dsimp [t]; linarith
  have ht₁ : t≤1 := by dsimp [t]; linarith
  have he : G u=bern5 (148778927/9765625 : ℝ) (145449689/9765625 : ℝ) (141689273/9765625 : ℝ) (137498911/9765625 : ℝ) (132882827/9765625 : ℝ) (127848589/9765625 : ℝ) t := by dsimp [G,bern5,t]; ring
  rw [he]
  exact bern5_bound _ _ _ _ _ _ t _ ht₀ ht₁ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem G_bound_32 (u : ℝ) (hl : (16/25 : ℝ)≤u) (hh : u≤(33/50 : ℝ)) :
    |G u|≤(1691/100 : ℝ) := by
  let t := 50*u-32
  have ht₀ : 0≤t := by dsimp [t]; linarith
  have ht₁ : t≤1 := by dsimp [t]; linarith
  have he : G u=bern5 (127848589/9765625 : ℝ) (122814351/9765625 : ℝ) (117361959/9765625 : ℝ) (111498981/9765625 : ℝ) (105236329/9765625 : ℝ) (98588611/9765625 : ℝ) t := by dsimp [G,bern5,t]; ring
  rw [he]
  exact bern5_bound _ _ _ _ _ _ t _ ht₀ ht₁ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem G_bound_33 (u : ℝ) (hl : (33/50 : ℝ)≤u) (hh : u≤(17/25 : ℝ)) :
    |G u|≤(1691/100 : ℝ) := by
  let t := 50*u-33
  have ht₀ : 0≤t := by dsimp [t]; linarith
  have ht₁ : t≤1 := by dsimp [t]; linarith
  have he : G u=bern5 (98588611/9765625 : ℝ) (91940893/9765625 : ℝ) (84908109/9765625 : ℝ) (77504867/9765625 : ℝ) (69749471/9765625 : ℝ) (61664273/9765625 : ℝ) t := by dsimp [G,bern5,t]; ring
  rw [he]
  exact bern5_bound _ _ _ _ _ _ t _ ht₀ ht₁ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem G_bound_34 (u : ℝ) (hl : (17/25 : ℝ)≤u) (hh : u≤(7/10 : ℝ)) :
    |G u|≤(1691/100 : ℝ) := by
  let t := 50*u-34
  have ht₀ : 0≤t := by dsimp [t]; linarith
  have ht₁ : t≤1 := by dsimp [t]; linarith
  have he : G u=bern5 (61664273/9765625 : ℝ) (2143163/390625 : ℝ) (1806563/390625 : ℝ) (291533/78125 : ℝ) (43901/15625 : ℝ) (5819/3125 : ℝ) t := by dsimp [G,bern5,t]; ring
  rw [he]
  exact bern5_bound _ _ _ _ _ _ t _ ht₀ ht₁ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem G_bound_35 (u : ℝ) (hl : (7/10 : ℝ)≤u) (hh : u≤(18/25 : ℝ)) :
    |G u|≤(1691/100 : ℝ) := by
  let t := 50*u-35
  have ht₀ : 0≤t := by dsimp [t]; linarith
  have ht₁ : t≤1 := by dsimp [t]; linarith
  have he : G u=bern5 (5819/3125 : ℝ) (14289/15625 : ℝ) (-4587/78125 : ℝ) (-411873/390625 : ℝ) (-808181/390625 : ℝ) (-30256523/9765625 : ℝ) t := by dsimp [G,bern5,t]; ring
  rw [he]
  exact bern5_bound _ _ _ _ _ _ t _ ht₀ ht₁ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem G_bound (u : ℝ) (hl : (21/50 : ℝ)≤u) (hh : u≤36/50) :
    |G u|≤(1691/100 : ℝ) := by
  by_cases H21 : u≤(11/25 : ℝ)
  · exact G_bound_21 u (by linarith) H21
  by_cases H22 : u≤(23/50 : ℝ)
  · exact G_bound_22 u (by linarith) H22
  by_cases H23 : u≤(12/25 : ℝ)
  · exact G_bound_23 u (by linarith) H23
  by_cases H24 : u≤(1/2 : ℝ)
  · exact G_bound_24 u (by linarith) H24
  by_cases H25 : u≤(13/25 : ℝ)
  · exact G_bound_25 u (by linarith) H25
  by_cases H26 : u≤(27/50 : ℝ)
  · exact G_bound_26 u (by linarith) H26
  by_cases H27 : u≤(14/25 : ℝ)
  · exact G_bound_27 u (by linarith) H27
  by_cases H28 : u≤(29/50 : ℝ)
  · exact G_bound_28 u (by linarith) H28
  by_cases H29 : u≤(3/5 : ℝ)
  · exact G_bound_29 u (by linarith) H29
  by_cases H30 : u≤(31/50 : ℝ)
  · exact G_bound_30 u (by linarith) H30
  by_cases H31 : u≤(16/25 : ℝ)
  · exact G_bound_31 u (by linarith) H31
  by_cases H32 : u≤(33/50 : ℝ)
  · exact G_bound_32 u (by linarith) H32
  by_cases H33 : u≤(17/25 : ℝ)
  · exact G_bound_33 u (by linarith) H33
  by_cases H34 : u≤(7/10 : ℝ)
  · exact G_bound_34 u (by linarith) H34
  exact G_bound_35 u (by linarith) (by linarith)

theorem T11_deriv_upper (x : ℝ) (hx : leftI≤x ∧ x≤rightI) :
    |(T 11).derivative.eval x|≤(1691/100 : ℝ) := by
  have hl : -(8413/10000 : ℝ)≤x := le_trans (le_of_lt leftI_bounds.1) hx.1
  have hr : x≤ -(6548/10000 : ℝ) := le_trans hx.2 (le_of_lt rightI_bounds.2)
  have hlo : (6548/10000 : ℝ)≤-x := by linarith
  have hhi : -x≤(8413/10000 : ℝ) := by linarith
  have Hp1 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤6548/10000) hlo 2
  have Hp2 := pow_le_pow_left₀ (by linarith : 0≤ -x) hhi 2
  rw [neg_sq] at Hp1 Hp2
  have H := G_bound (x^2) (by linarith) (by linarith)
  rw [T11_deriv_eval]
  have he : G (x^2)=11264*x^10-25344*x^8+19712*x^6-6160*x^4+660*x^2-11 := by unfold G; ring
  rw [← he]
  exact H

#print axioms bern5_bound
#print axioms T11_deriv_upper
end BN
