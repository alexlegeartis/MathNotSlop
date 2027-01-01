import Core
open Real Set Filter
open scoped Classical Topology
namespace Seiffert
noncomputable section

def diffPow (a t : ℝ) : ℝ := (1+t)^a-(1-t)^a

def sumPow (a t : ℝ) : ℝ := (1+t)^a+(1-t)^a

def Bt (r t : ℝ) : ℝ := (r/2)*diffPow (r-1) t

def Btt (r t : ℝ) : ℝ := (r*(r-1)/2)*sumPow (r-2) t

theorem plus_rpow_deriv (r : ℝ) {t : ℝ} (ht:-1<t) : HasDerivAt (fun t => (1+t)^r) (r*(1+t)^(r-1)) t := by
  have H := (Real.hasDerivAt_rpow_const (p:=r) (Or.inl (by linarith : 1+t≠0))).comp t ((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id t))
  simpa only [Function.comp_def,zero_add,mul_one] using H

theorem minus_rpow_deriv (r : ℝ) {t : ℝ} (ht:t<1) : HasDerivAt (fun t => (1-t)^r) (-r*(1-t)^(r-1)) t := by
  have H := (Real.hasDerivAt_rpow_const (p:=r) (Or.inl (by linarith : 1-t≠0))).comp t ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t))
  simpa only [Function.comp_def,zero_sub,mul_neg, mul_one,neg_mul] using H

theorem diffPow_deriv (a : ℝ) {t:ℝ} (hl:-1<t) (hu:t<1) : HasDerivAt (diffPow a) (a*sumPow (a-1) t) t := by
  convert (plus_rpow_deriv a hl).sub (minus_rpow_deriv a hu) using 1 <;> try rfl
  unfold sumPow; ring

theorem sumPow_deriv (a : ℝ) {t:ℝ} (hl:-1<t) (hu:t<1) : HasDerivAt (sumPow a) (a*diffPow (a-1) t) t := by
  convert (plus_rpow_deriv a hl).add (minus_rpow_deriv a hu) using 1 <;> try rfl
  unfold diffPow; ring

theorem B_deriv (r : ℝ) {t:ℝ} (hl:-1<t) (hu:t<1) : HasDerivAt (B r) (Bt r t) t := by
  have H := ((plus_rpow_deriv r hl).add (minus_rpow_deriv r hu)).div_const 2
  convert H using 1 <;> try rfl
  unfold Bt diffPow; ring

theorem Bt_deriv (r : ℝ) {t:ℝ} (hl:-1<t) (hu:t<1) : HasDerivAt (Bt r) (Btt r t) t := by
  convert (diffPow_deriv (r-1) hl hu).const_mul (r/2) using 1 <;> try rfl
  unfold Btt; rw [show r-1-1=r-2 by ring]; ring

theorem M_deriv (r : ℝ) (hr:r≠0) {t:ℝ} (hl:-1<t) (hu:t<1) :
    HasDerivAt (M r) ((1/r)*(B r t)^(1/r-1)*Bt r t) t := by
  rw [show M r = fun t => (B r t)^(1/r) by funext t; simp [M,hr]]
  exact (Real.hasDerivAt_rpow_const (p:=1/r) (Or.inl (B_pos r hl hu).ne')).comp t (B_deriv r hl hu)

def K (a t : ℝ) : ℝ := diffPow a t-a*t*sumPow (a-1) t

theorem K_deriv (a : ℝ) {t : ℝ} (hl:-1<t) (hu:t<1) :
    HasDerivAt (K a) (-(a*(a-1)*t*diffPow (a-2) t)) t := by
  have H := (diffPow_deriv a hl hu).sub (((hasDerivAt_id t).const_mul a).mul (sumPow_deriv (a-1) hl hu))
  convert H using 1 <;> try rfl
  simp only [id_eq,mul_one]
  rw [show a-1-1=a-2 by ring]
  ring

theorem diffPow_neg {a t:ℝ} (ha:a<0) (ht:0<t) (hu:t<1) : diffPow a t<0 := by
  unfold diffPow
  exact sub_neg.mpr (Real.rpow_lt_rpow_of_neg (by linarith : 0<1-t) (by linarith : 1-t<1+t) ha)

theorem K_pos {a t:ℝ} (ha:1<a) (ha':a<2) (ht:0<t) (hu:t<1) : 0<K a t := by
  have hm : StrictMonoOn (K a) (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
    · intro s hs; exact (K_deriv a (by linarith [hs.1]) (lt_of_le_of_lt hs.2 hu)).differentiableAt.continuousAt.continuousWithinAt
    · intro s hs; rw [interior_Icc] at hs
      rw [(K_deriv a (by linarith [hs.1]) (lt_trans hs.2 hu)).deriv]
      have hn := diffPow_neg (a:=a-2) (by linarith) hs.1 (lt_trans hs.2 hu)
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos (mul_pos (by linarith : 0<a) (by linarith : 0<a-1)) hs.1) hn)
  have H := hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  simpa [K,diffPow] using H

theorem central_diff_antitone {a:ℝ} (ha:1<a) (ha':a<2) : StrictAntiOn (fun t => diffPow a t/t) (Ioo 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
  · intro t ht; exact ((diffPow_deriv a (by linarith [ht.1]) ht.2).div (hasDerivAt_id t) ht.1.ne').differentiableAt.continuousAt.continuousWithinAt
  · intro t ht; rw [isOpen_Ioo.interior_eq] at ht
    have H := ((diffPow_deriv a (by linarith [ht.1]) ht.2).div (hasDerivAt_id t) ht.1.ne').deriv
    change deriv (diffPow a / id) t < 0
    rw [H]
    apply div_neg_of_neg_of_pos _ (pow_pos ht.1 _)
    have hK := K_pos ha ha' ht.1 ht.2
    unfold K at hK
    simp only [id_eq,mul_one]
    nlinarith

theorem F_deriv (r:ℝ) {y:ℝ} (hy:0<y) (hu:y<1) : HasDerivAt (F r) (r/4*(diffPow (r-1) (√y)/√y)) y := by
  have hs := Real.sqrt_pos.2 hy
  have hs' : √y<1 := (Real.sqrt_lt' (by norm_num)).2 (by simpa using hu)
  have H := (B_deriv r (by linarith) hs').comp y (Real.hasDerivAt_sqrt hy.ne')
  convert H using 1 <;> try rfl
  unfold Bt; field_simp [hs.ne']; ring

theorem F_strictConcave {r:ℝ} (hr:2<r) (hr':r<3) : StrictConcaveOn ℝ (Icc 0 1) (F r) := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 1)
  · exact ((B_cont_pos (by linarith : 0≤r)).comp Real.continuous_sqrt).continuousOn
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(F_deriv r hx.1 hx.2).deriv,(F_deriv r hy.1 hy.2).deriv]
    have hxs : 0<√x := Real.sqrt_pos.2 hx.1
    have hys : 0<√y := Real.sqrt_pos.2 hy.1
    have hxs' : √x<1 := (Real.sqrt_lt' (by norm_num)).2 (by simpa using hx.2)
    have hys' : √y<1 := (Real.sqrt_lt' (by norm_num)).2 (by simpa using hy.2)
    have H := central_diff_antitone (a:=r-1) (by linarith) (by linarith) ⟨hxs,hxs'⟩ ⟨hys,hys'⟩ (Real.sqrt_lt_sqrt hx.1.le hxy)
    exact mul_lt_mul_of_pos_left H (by linarith)

end
end Seiffert
