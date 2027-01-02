import Cone
namespace BrownVertex
open Real Set Filter
open scoped Topology
noncomputable def h (p : Pt) : ℝ :=
  (rr p)^((9:ℝ)/4) - 3/4*(rr p)^((1:ℝ)/4)*(xx p^2+yy p^2)
noncomputable def g (p : Pt) : ℝ :=
  rr p/4 + √2*(xx p+yy p)/4 + xx p*yy p/(2*rr p)
noncomputable def lap (f : Pt → ℝ) (p : Pt) :=
  deriv (deriv (fun r => f (r,xx p,yy p))) (rr p) +
  deriv (deriv (fun x => f (rr p,x,yy p))) (xx p) +
  deriv (deriv (fun y => f (rr p,xx p,y))) (yy p)
lemma g_prod {p : Pt} (hp : rr p ≠ 0) : g p = U p * A p / rr p := by
  unfold g U A
  field_simp
  nlinarith [congrArg (fun t : ℝ => t * xx p * yy p) sq_two]
lemma h_power {r : ℝ} (hr : 0 < r) : r^((9:ℝ)/4) = r^((1:ℝ)/4)*r^2 := by
  rw [show (9:ℝ)/4=(1:ℝ)/4+2 by norm_num,Real.rpow_add hr,Real.rpow_two]
lemma h_bounds {p : Pt} (hr : 0 < rr p) (hc : cone p) :
    (rr p)^((9:ℝ)/4)/4 ≤ h p ∧ h p ≤ (rr p)^((9:ℝ)/4) := by
  have H := cone_squares hc
  have E := h_power hr
  have hp : 0 ≤ rr p ^ ((1:ℝ)/4) := by positivity
  unfold h
  constructor
  · rw [E]
    nlinarith [mul_nonneg hp (sub_nonneg.mpr H)]
  · exact sub_le_self _ (by positivity)
lemma deriv_h_r (r x y : ℝ) (hr : 0 < r) :
    deriv (fun z => h (z,x,y)) r =
      (9/4)*r^((5:ℝ)/4) - (3/16)* r^(-(3:ℝ)/4)*(x^2+y^2) := by
  have E := (Real.hasDerivAt_rpow_const (x:=r) (p:=(9:ℝ)/4) (Or.inl hr.ne'))
  have F := (Real.hasDerivAt_rpow_const (x:=r) (p:=(1:ℝ)/4) (Or.inl hr.ne'))
  have H := E.sub (((F.const_mul (3/4:ℝ)).mul_const (x^2+y^2)))
  unfold h rr xx yy
  convert! H.deriv using 1
  norm_num <;> simp <;> ring <;> simp
lemma deriv2_h_r (r x y : ℝ) (hr : 0 < r) :
    deriv (deriv (fun z => h (z,x,y))) r =
      (45/16)*r^((1:ℝ)/4) + (9/64)*r^(-(7:ℝ)/4)*(x^2+y^2) := by
  have e : deriv (fun z => h (z,x,y)) =ᶠ[𝓝 r] (fun t =>
    (9/4)*t^((5:ℝ)/4) - (3/16)*t^(-(3:ℝ)/4)*(x^2+y^2)) := by
    filter_upwards [lt_mem_nhds hr] with t ht using deriv_h_r t x y ht
  have E := (Real.hasDerivAt_rpow_const (x:=r) (p:=(5:ℝ)/4) (Or.inl hr.ne')).const_mul (9/4:ℝ)
  have F := ((Real.hasDerivAt_rpow_const (x:=r) (p:=-(3:ℝ)/4) (Or.inl hr.ne')).const_mul (3/16:ℝ)).mul_const (x^2+y^2)
  rw [e.deriv_eq]
  convert! (E.sub F).deriv using 1
  norm_num; ring
lemma deriv_h_x (r x y : ℝ) :
    deriv (fun z => h (r,z,y)) x = -(3/2)*r^((1:ℝ)/4)*x := by
  have H := ((hasDerivAt_id x).pow 2).add (hasDerivAt_const x (y^2))
  have J := (hasDerivAt_const x (r^((9:ℝ)/4))).sub (H.const_mul (3/4*r^((1:ℝ)/4)))
  unfold h rr xx yy
  convert! J.deriv using 1 <;> simp [id] <;> ring
lemma deriv_h_y (r x y : ℝ) :
    deriv (fun z => h (r,x,z)) y = -(3/2)*r^((1:ℝ)/4)*y := by
  have H := (hasDerivAt_const y (x^2)).add ((hasDerivAt_id y).pow 2)
  have J := (hasDerivAt_const y (r^((9:ℝ)/4))).sub (H.const_mul (3/4*r^((1:ℝ)/4)))
  unfold h rr xx yy
  convert! J.deriv using 1 <;> simp [id] <;> ring
lemma lap_h {p : Pt} (hr : 0 < rr p) :
    lap h p = -(3/16)*rr p^((1:ℝ)/4) + (9/64)*rr p^(-(7:ℝ)/4)*(xx p^2+yy p^2) := by
  unfold lap
  rw [deriv2_h_r _ _ _ hr]
  rw [show deriv (fun z => h (rr p,z,yy p)) = (fun x => -(3/2)*rr p^((1:ℝ)/4)*x) from funext (fun x => deriv_h_x _ x _),
      show deriv (fun z => h (rr p,xx p,z)) = (fun y => -(3/2)*rr p^((1:ℝ)/4)*y) from funext (fun y => deriv_h_y _ _ y)]
  simp only [deriv_const_mul_id]
  ring
lemma lap_h_nonpos {p : Pt} (hr : 0 < rr p) (hc : cone p) : lap h p ≤ 0 := by
  rw [lap_h hr]
  have E : rr p ^ (-(7:ℝ)/4) * rr p ^ 2 = rr p ^ ((1:ℝ)/4) := by
    rw [← Real.rpow_two,← Real.rpow_add hr]; congr 1 <;> norm_num
  have H := mul_le_mul_of_nonneg_left (cone_squares hc) (by positivity : 0 ≤ rr p ^ (-(7:ℝ)/4))
  rw [E] at H
  nlinarith [show 0 ≤ rr p ^ ((1:ℝ)/4) by positivity]
lemma deriv_g_r (r x y : ℝ) (hr : r ≠ 0) :
    deriv (fun z => g (z,x,y)) r = 1/4 - x*y/(2*r^2) := by
  have E := ((hasDerivAt_id r).div_const 4).add (hasDerivAt_const r (√2*(x+y)/4))
  have F := (hasDerivAt_const r (x*y)).div ((hasDerivAt_id r).const_mul 2) (mul_ne_zero (by norm_num) hr)
  unfold g rr xx yy
  convert! (E.add F).deriv using 1 <;> simp only [id_eq] <;> field_simp <;> ring
lemma deriv2_g_r (r x y : ℝ) (hr : 0 < r) :
    deriv (deriv (fun z => g (z,x,y))) r = x*y/r^3 := by
  have e : deriv (fun z => g (z,x,y)) =ᶠ[𝓝 r] (fun t => 1/4-x*y/(2*t^2)) := by
    filter_upwards [lt_mem_nhds hr] with t ht using deriv_g_r t x y ht.ne'
  rw [e.deriv_eq]
  have E := (hasDerivAt_const r (1/4:ℝ)).sub ((hasDerivAt_const r (x*y)).div (((hasDerivAt_id r).pow 2).const_mul 2) (by positivity : 2*r^2 ≠ 0))
  convert! E.deriv using 1 <;> simp only [Pi.pow_apply,id_eq] <;> field_simp <;> ring
lemma g_x (r x y : ℝ) :
    deriv (fun z => g (r,z,y)) x = √2/4 + y/(2*r) := by
  have H := (hasDerivAt_const x (r/4)).add ((((hasDerivAt_id x).add_const y).const_mul (√2)).div_const 4)
  have J := H.add (((hasDerivAt_id x).mul_const y).div_const (2*r))
  unfold g rr xx yy
  convert! J.deriv using 1 <;> simp [id] <;> ring
lemma g_y (r x y : ℝ) :
    deriv (fun z => g (r,x,z)) y = √2/4 + x/(2*r) := by
  have H := (hasDerivAt_const y (r/4)).add ((((hasDerivAt_id y).const_add x).const_mul (√2)).div_const 4)
  have J := H.add (((hasDerivAt_id y).const_mul x).div_const (2*r))
  unfold g rr xx yy
  convert! J.deriv using 1 <;> simp [id] <;> ring
lemma lap_g {p : Pt} (hr : 0 < rr p) : lap g p = xx p*yy p/(rr p)^3 := by
  unfold lap
  rw [deriv2_g_r _ _ _ hr]
  rw [show deriv (fun z => g (rr p,z,yy p)) = (fun _ => √2/4 + yy p/(2*rr p)) from funext (fun x => g_x _ x _),
      show deriv (fun z => g (rr p,xx p,z)) = (fun _ => √2/4 + xx p/(2*rr p)) from funext (fun y => g_y _ _ y)]
  simp only [deriv_const,add_zero]
lemma h_smooth : ContDiffOn ℝ 2 h {p : Pt | 0 < rr p} := by
  have cR : ContDiff ℝ 2 rr := contDiff_fst
  have cX : ContDiff ℝ 2 xx := contDiff_fst.comp contDiff_snd
  have cY : ContDiff ℝ 2 yy := contDiff_snd.comp contDiff_snd
  unfold h
  have R (a : ℝ) : ContDiffOn ℝ 2 (fun p : Pt => rr p ^ a) {p : Pt | 0 < rr p} :=
    cR.contDiffOn.rpow_const_of_ne (fun p hp => ne_of_gt hp)
  exact (R _).sub (((contDiff_const.contDiffOn.mul (R _))).mul ((cX.pow 2).add (cY.pow 2)).contDiffOn)
lemma g_smooth : ContDiffOn ℝ 2 g {p : Pt | 0 < rr p} := by
  have cR : ContDiff ℝ 2 rr := contDiff_fst
  have cX : ContDiff ℝ 2 xx := contDiff_fst.comp contDiff_snd
  have cY : ContDiff ℝ 2 yy := contDiff_snd.comp contDiff_snd
  unfold g
  apply ((cR.div_const 4).add ((contDiff_const.mul (cX.add cY)).div_const 4)).contDiffOn.add
  intro p hp
  exact (((cX.mul cY).contDiffAt.div ((contDiff_const.mul cR).contDiffAt) (mul_ne_zero (by norm_num) (ne_of_gt hp) : (2:ℝ)*rr p ≠ 0))).contDiffWithinAt
end BrownVertex
