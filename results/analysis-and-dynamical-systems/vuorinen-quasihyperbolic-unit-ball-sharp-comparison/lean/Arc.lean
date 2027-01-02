import Sharp
namespace QHyp
open Set Filter
open scoped Topology
noncomputable def R0 (t : ℝ) : ℝ := 2*t/(1+2*t)
noncomputable def d0 (t : ℝ) : ℝ := 1/(1+2*t)
theorem start_values {t : ℝ} (ht : 0<t) :
    0<d0 t ∧ d0 t<1/(1+t) ∧ 0<R0 t ∧ R0 t=1-d0 t ∧ t*d0 t=R0 t/2 := by
  have h1 : 0<1+2*t := by positivity
  have h2 : 0<1+t := by positivity
  refine ⟨by unfold d0; positivity,?_ ,by unfold R0; positivity,?_,?_⟩
  · unfold d0
    exact one_div_lt_one_div_of_lt h2 (by linarith)
  · unfold R0 d0; field_simp; ring
  · unfold R0 d0; ring
theorem rad_start {t : ℝ} (ht : 0<t) : rad t (d0 t)=R0 t*√3/2 := by
  obtain ⟨hd,hD,hR,hR',hp⟩ := start_values ht
  obtain ⟨_,_,_,hr,he⟩ := sharp_radius ht hd hD
  rw [←hR',hp] at he
  have h3 : (√(3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  have H : (R0 t*√3/2)^2=(rad t (d0 t))^2 := by rw [he]; linear_combination (R0 t)^2/4*h3
  nlinarith [Real.sqrt_nonneg (3:ℝ),mul_nonneg hR.le (Real.sqrt_nonneg (3:ℝ))]
noncomputable def arc (n : ℕ) (t c : ℝ) : V n :=
  v2 n (R0 t*((1-c)*√3/2+√(1-c^2)/2))
    (R0 t*(-(1-c)/2+√(1-c^2)*√3/2))
theorem arc_cont (n : ℕ) (t : ℝ) : Continuous (arc n t) := by
  apply v2_cont <;> unfold R0 <;> fun_prop
theorem arc_first (n : ℕ) (t : ℝ) : arc n t 1=0 := by simp [arc]
theorem arc_last (n : ℕ) {t : ℝ} (ht : 0<t) : arc n t (1/2)=X n t (d0 t) := by
  obtain ⟨hd,hD,hR,hR',hp⟩ := start_values ht
  have H : √(1-(1/2:ℝ)^2)=√3/2 := by
    have H1 : (√(1-(1/2:ℝ)^2))^2=3/4 := by rw [Real.sq_sqrt] <;> norm_num
    have H2 : (√(3:ℝ)/2)^2=3/4 := by rw [div_pow,Real.sq_sqrt] <;> norm_num
    nlinarith [Real.sqrt_nonneg (1-(1/2:ℝ)^2),Real.sqrt_nonneg (3:ℝ)]
  unfold arc X
  rw [rad_start ht,hp,H]
  congr 1
  · ring
  · have H3 : (√(3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
    calc
      _ = R0 t*(-1/4+(√(3:ℝ))^2/4) := by ring
      _ = _ := by rw [H3]; ring
theorem arc_norms (n : ℕ) {t c : ℝ} (ht : 0<t) (hc : c∈Icc (1/2:ℝ) 1) :
    ‖arc n t c‖≤R0 t ∧ ‖Y n t (d0 t)‖=R0 t ∧ ‖arc n t c-Y n t (d0 t)‖=R0 t := by
  obtain ⟨hd,hD,hR,hR',hp⟩ := start_values ht
  have h3 : (√(3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  have h4 : (√(1-c^2))^2=1-c^2 := Real.sq_sqrt (by nlinarith [hc.1,hc.2])
  have ha : ‖arc n t c‖^2=2*(R0 t)^2*(1-c) := by
    unfold arc
    rw [v2_norm_sq]
    linear_combination ((R0 t)^2*((1-c)^2+(√(1-c^2))^2)/4)*h3+(R0 t)^2*h4
  have hY := (sharp_norms n ht hd hD).2.1
  rw [←hR'] at hY
  have hL : ‖arc n t c-Y n t (d0 t)‖^2=(R0 t)^2 := by
    rw [arc,Y,v2_sub,v2_norm_sq,rad_start ht,hp]
    linear_combination ((R0 t)^2*(c^2+(√(1-c^2))^2)/4)*h3+(R0 t)^2*h4
  refine ⟨?_,hY,?_⟩
  · have h : 2*(1-c)≤1 := by linarith [hc.1]
    have K := mul_le_mul_of_nonneg_left h (sq_nonneg (R0 t))
    nlinarith [norm_nonneg (arc n t c)]
  · nlinarith [norm_nonneg (arc n t c-Y n t (d0 t))]
theorem arc_data (n : ℕ) {t c : ℝ} (ht : 0<t) (hc : c∈Icc (1/2:ℝ) 1) :
    0<deltaB (arc n t c) ∧ 0<deltaB (Y n t (d0 t)) ∧ tRatio (arc n t c) (Y n t (d0 t))=t := by
  obtain ⟨hd,hD,hR,hR',hp⟩ := start_values ht
  obtain ⟨hx,hy,hl⟩ := arc_norms n ht hc
  unfold tRatio deltaB
  rw [hy,hl,min_eq_right (by linarith)]
  refine ⟨by linarith,by linarith,?_⟩
  rw [hR',show 1-(1-d0 t)=d0 t by ring]
  apply (div_eq_iff (by positivity : 2*d0 t≠0)).mpr
  linarith
end QHyp
