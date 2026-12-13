import Budget
namespace OSP.Kuperberg

noncomputable def h : ℝ := 1/2-1/L
noncomputable def S : ℝ := 1-M/8
noncomputable def P : ℝ := 1/4-(M-2)/16
noncomputable def J : ℝ := P+(h-k)*(S-h)

theorem depth_product_aux {a b : ℝ} (ha : h≤a) (hb : h≤b) (hs : S≤a+b) :
    (h-k)*(S-h)≤(a-k)*b := by
  have hk : k<h := by norm_num [k,h,L]
  have h0 : 0≤h := by norm_num [h,L]
  by_cases e : a≤S-h
  · have hh : S-a≤b := by linarith
    have H := mul_le_mul_of_nonneg_left hh (show 0≤a-k by linarith)
    have one := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr e)
    have two := mul_nonneg (sub_nonneg.mpr ha) (show 0≤k by norm_num [k])
    nlinarith only [H,one,two]
  · have h' : (S-h)-k≤a-k := by linarith
    have H := mul_le_mul_of_nonneg_right h' h0
    have H' := mul_le_mul_of_nonneg_left hb (show 0≤a-k by linarith)
    have s : 0≤S-2*h := by norm_num [S,M,h,L]
    have H'' := mul_nonneg s (show 0≤k by norm_num [k])
    nlinarith only [H,H',H'']

theorem deeper_with_shallow {a b R T : ℝ} (ha : h≤a) (hb : h≤b)
    (hs : S≤a+b) (hp : P≤a*b) (hR : 2*a-k≤R) (hT : b≤T) :
    J≤R*T := by
  have hk : k<h := by norm_num [k,h,L]
  have h0 : 0≤h := by norm_num [h,L]
  have zz : 0≤(2*a-k) := by linarith
  have hTb : 0≤b := h0.trans hb
  have eq := mul_le_mul hR hT hTb (zz.trans hR)
  have aux := depth_product_aux ha hb hs
  unfold J
  nlinarith only [eq,hp,aux]

theorem flank_support_algebra {X Y r YR m E : ℝ}
    (hr : 1<r) (g₁ : 0≤(1/2:ℝ)-m*(1-YR)/(2*(r-1)))
    (g₂ : 0≤(1/2:ℝ)+m*(1+YR)/(2*(r-1)))
    (g₁' : (1/2:ℝ)-m*(1-YR)/(2*(r-1))≤1)
    (g₂' : (1/2:ℝ)+m*(1+YR)/(2*(r-1))≤1)
    (paid : max 0 ((1+YR)*(X-r)-(r-1)*(Y-YR)) +
      max 0 ((1-YR)*(X-r)+(r-1)*(Y-YR)) ≤ 2*E) :
    X-r+m*(Y-YR)≤2*E := by
  let a := (1/2:ℝ)-m*(1-YR)/(2*(r-1))
  let b := (1/2:ℝ)+m*(1+YR)/(2*(r-1))
  let U := (1+YR)*(X-r)-(r-1)*(Y-YR)
  let V := (1-YR)*(X-r)+(r-1)*(Y-YR)
  have eq : X-r+m*(Y-YR)=a*U+b*V := by
    dsimp [a,b,U,V]
    field_simp [show r-1≠0 by linarith]
    <;> ring
  rw [eq]
  calc
    _ ≤ 1*(max 0 U)+1*(max 0 V) := add_le_add
      ((mul_le_mul_of_nonneg_left (le_max_right 0 U) g₁).trans (mul_le_mul_of_nonneg_right g₁' (le_max_left 0 U)))
      ((mul_le_mul_of_nonneg_left (le_max_right 0 V) g₂).trans (mul_le_mul_of_nonneg_right g₂' (le_max_left 0 V)))
    _ ≤ _ := by simpa using paid

#print axioms deeper_with_shallow
#print axioms flank_support_algebra
end OSP.Kuperberg
