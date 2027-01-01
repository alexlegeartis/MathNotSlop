import Core
open Real Set Filter
open scoped Classical Topology
namespace Seiffert
noncomputable section

def H (y:ℝ) : ℝ := (15+4*y)/(15+9*y)

def A (y u:ℝ) : ℝ := u^3*(1+y)^2+u^2*(1-y)-u*(2*y+8)+6

theorem H_pos {y : ℝ} (hy : 0≤y) : 0<H y := by unfold H; positivity

theorem H_le_one {y : ℝ} (hy : 0≤y) : H y≤1 := (div_le_iff₀ (by linarith : 0<15+9*y)).2 (by linarith)

theorem arctan_bound_deriv (t : ℝ) : HasDerivAt (fun t => t*H (t^2)-Real.arctan t)
    (4*t^6/((1+t^2)*(3*t^2+5)^2)) t := by
  have hnum := (hasDerivAt_const t (15:ℝ)).add (((hasDerivAt_id t).pow 2).const_mul 4)
  have hden := (hasDerivAt_const t (15:ℝ)).add (((hasDerivAt_id t).pow 2).const_mul 9)
  have hquot := hnum.div hden (by positivity : 15+9*t^2≠0)
  have hfun := ((hasDerivAt_id t).mul hquot).sub (Real.hasDerivAt_arctan t)
  convert hfun using 1 <;> try rfl
  simp only [id_eq,Pi.add_apply,Pi.div_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,zero_add,mul_one,one_mul]
  field_simp
  ring

theorem arctan_upper {t : ℝ} (ht:0≤t) : Real.arctan t≤t*H (t^2) := by
  let f : ℝ→ℝ := fun t => t*H (t^2)-Real.arctan t
  have hm : Monotone f := monotone_of_deriv_nonneg (fun x => (arctan_bound_deriv x).differentiableAt) (fun x => by rw [(arctan_bound_deriv x).deriv]; positivity)
  have hh := hm ht
  dsimp [f] at hh
  simp at hh
  linarith

theorem h_le_H {y : ℝ} (hy : 0≤y) : h y≤H y := by
  by_cases he : y=0
  · subst y; norm_num [h,H]
  · have hs : 0<√y := Real.sqrt_pos.2 (lt_of_le_of_ne hy (Ne.symm he))
    have hb := arctan_upper hs.le
    rw [Real.sq_sqrt hy] at hb
    rw [h,if_neg he]
    exact (div_le_iff₀ hs).2 (by linarith [hb])

theorem A_at_H {y : ℝ} (hy : 0<y) : 0<A y (H y) := by
  have hden : 0<15+9*y := by positivity
  have hd : 0<3*y+5 := by positivity
  have he : A y (H y)=4*y^2*(16*y^3+14*y^2+55*y+150)/(27*(3*y+5)^3) := by
    unfold A H; field_simp; ring
  rw [he]; positivity

theorem A'_H_neg {y : ℝ} (hy : 0≤y) (hy' : y≤1) :
    3*(H y)^2*(1+y)^2+2*(H y)*(1-y)-(2*y+8) < 0 := by
  have he : 3*(H y)^2*(1+y)^2+2*(H y)*(1-y)-(2*y+8) =
      (16*y^4+74*y^3-21*y^2-320*y-225)/(3*(3*y+5)^2) := by
    unfold H; field_simp; ring
  rw [he]
  apply div_neg_of_neg_of_pos _ (by positivity)
  have h3 : y^3≤1 := pow_le_one₀ hy hy'
  have h4 : y^4≤1 := pow_le_one₀ hy hy'
  nlinarith [sq_nonneg y]

theorem A_pos {y u : ℝ} (hy : 0<y) (hy' : y≤1) (hu : 0≤u) (huH : u≤H y) : 0<A y u := by
  let v := H y
  have hv : 0<v := H_pos hy.le
  have hder := A'_H_neg hy.le hy'
  change 3*v^2*(1+y)^2+2*v*(1-y)-(2*y+8)<0 at hder
  have h1 : u^2+u*v+v^2≤3*v^2 := by
    nlinarith [mul_nonneg hu (sub_nonneg.mpr huH),mul_nonneg hv.le (sub_nonneg.mpr huH)]
  have h2 : (u+v)*(1-y)≤2*v*(1-y) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hb : (u^2+u*v+v^2)*(1+y)^2+(u+v)*(1-y)-(2*y+8) ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (1+y))]
  have hc : A y v-A y u = (v-u)*((u^2+u*v+v^2)*(1+y)^2+(u+v)*(1-y)-(2*y+8)) := by unfold A; ring
  have hh : A y v≤A y u := by
    have H := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr huH) hb
    linarith
  exact (A_at_H hy).trans_le hh

end
end Seiffert
