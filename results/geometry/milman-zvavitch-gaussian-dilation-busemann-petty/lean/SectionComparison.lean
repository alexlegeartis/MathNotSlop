import Angular

namespace MZ
open Real MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology InnerProductSpace Pointwise
noncomputable section

namespace PerturbationPair

variable {N:ℕ} {p:PolarData N} (b:PerturbationPair p)

theorem scaled_power (v:Sphere (N+4)) (r:ℝ) :
    (r*b.K v)^(N+3)-(r*b.L v)^(N+3)=r^(N+3)*b.ε*b.w (v:Vec (N+4)) := by
  rw [mul_pow,mul_pow,b.power_eq]
  ring

theorem radius_pos {v:Sphere (N+4)} (h:b.L v<b.K v) : 0<b.w (v:Vec (N+4)) := by
  have hh:=pow_lt_pow_left₀ h (b.hL.positive v).le (show N+3≠0 by omega)
  rw [b.power_eq] at hh
  exact pos_of_mul_pos_right (by linarith : 0<b.ε*b.w (v:Vec (N+4))) b.eps_pos.le

theorem radius_neg {v:Sphere (N+4)} (h:b.K v<b.L v) : b.w (v:Vec (N+4))<0 := by
  have hh:=pow_lt_pow_left₀ h (b.hK.positive v).le (show N+3≠0 by omega)
  rw [b.power_eq] at hh
  exact neg_of_mul_neg_right (by linarith : b.ε*b.w (v:Vec (N+4))<0) b.eps_pos.le

theorem low_scaled {v:Sphere (N+4)} {r:ℝ} (hr:0<r) (h:r*b.L v<r*b.K v) :
    r*b.K v≤r*threshold := by
  have hh:b.L v<b.K v:=by
    by_contra hn
    have hb:=mul_le_mul_of_nonneg_left (le_of_not_gt hn) hr.le
    linarith
  have hv:=b.radius_pos hh
  exact mul_le_mul_of_nonneg_left (b.pos_low v hv).2.le hr.le

theorem high_scaled {v:Sphere (N+4)} {r:ℝ} (hr:0<r) (h:r*b.K v<r*b.L v) :
    r*threshold≤r*b.K v := by
  have hh:b.K v<b.L v:=by
    by_contra hn
    have hb:=mul_le_mul_of_nonneg_left (le_of_not_gt hn) hr.le
    linarith
  have hv:=b.radius_neg hh
  exact mul_le_mul_of_nonneg_left (b.neg_high v hv).2.le hr.le

/-- Literal weighted nonlinear inequality for every common dilation. -/
theorem weighted_point (φ:Density) (v:Sphere (N+4)) {r:ℝ} (hr:0<r) :
    (φ.f (r*threshold)*r^(N+3)*b.ε/((N:ℝ)+3))*b.w (v:Vec (N+4)) ≤
      primitive (N+2) φ.f (r*b.K v)-primitive (N+2) φ.f (r*b.L v) := by
  have hL:0≤r*b.L v:=mul_nonneg hr.le (b.hL.positive _).le
  have hK:0≤r*b.K v:=mul_nonneg hr.le (b.hK.positive _).le
  have hA:0≤r*threshold:=mul_nonneg hr.le (Real.sqrt_nonneg _)
  have hh:=weighted_interval (m:=N+2) φ hL hK hA (b.low_scaled hr) (b.high_scaled hr)
  change φ.f (r*threshold)*((r*b.K v)^(N+3)-(r*b.L v)^(N+3))/(((N+2:ℕ):ℝ)+1)≤_ at hh
  rw [b.scaled_power] at hh
  push_cast at hh
  calc
    _=φ.f (r*threshold)*(r^(N+3)*b.ε*b.w (v:Vec (N+4)))/((N:ℝ)+2+1):=by ring
    _≤_:=hh

/-- All corresponding central hyperplane sections in the stated radial density. -/
theorem section_order (φ:Density) (u:Sphere (N+4)) {r:ℝ} (hr:0<r) :
    sectionMass u φ.f (radialSet b.L r)≤sectionMass u φ.f (radialSet b.K r) := by
  letI:=p.τfinite u
  rw [p.sec u b.L b.hL.cont (fun v=>(b.hL.positive v).le) φ.f φ.cont r hr.le,
    p.sec u b.K b.hK.cont (fun v=>(b.hK.positive v).le) φ.f φ.cont r hr.le]
  let c:=φ.f (r*threshold)*r^(N+3)*b.ε/((N:ℝ)+3)
  have hc:0≤c:=by
    unfold c
    have hφ:0<φ.f (r*threshold):=φ.pos _ (mul_nonneg hr.le (Real.sqrt_nonneg _))
    exact div_nonneg (mul_nonneg (mul_nonneg hφ.le (pow_nonneg hr.le _)) b.eps_pos.le) (by positivity)
  have iw:Integrable (fun v:Equator u=>b.w (eqIncl v:Vec (N+4))) (p.τ u):=
    eq_integ (b.w_cont.comp (continuous_subtype_val.comp (eqIncl_cont u)))
  have il:Integrable (fun v:Equator u=>primitive (N+2) φ.f (r*b.L (eqIncl v))) (p.τ u):=
    equ_integ φ.cont b.hL.cont r
  have ik:Integrable (fun v:Equator u=>primitive (N+2) φ.f (r*b.K (eqIncl v))) (p.τ u):=
    equ_integ φ.cont b.hK.cont r
  have hh:=integral_mono (iw.const_mul c) (ik.sub il) (fun v=>b.weighted_point φ (eqIncl v) hr)
  change (∫ v:Equator u,c*b.w (eqIncl v:Vec (N+4)) ∂p.τ u)≤
    ∫ v:Equator u,primitive (N+2) φ.f (r*b.K (eqIncl v))-primitive (N+2) φ.f (r*b.L (eqIncl v)) ∂p.τ u at hh
  rw [integral_const_mul,integral_sub ik il] at hh
  unfold equatorial
  linarith [mul_nonneg hc (b.eqsign u)]

/-- Ordinary unweighted section order persists after every radial
truncation, including the zero cutoff. -/
theorem trunc_order (u:Sphere (N+4)) {r R:ℝ} (hr:0<r) (hR:0≤R) :
    sectionMass u (fun _=>1) (radialSet b.L r∩Metric.closedBall 0 R)≤
      sectionMass u (fun _=>1) (radialSet b.K r∩Metric.closedBall 0 R) := by
  letI:=p.τfinite u
  rw [radial_trunc,radial_trunc]
  let l:Radius (N+4):=fun v=>min R (r*b.L v)
  let k:Radius (N+4):=fun v=>min R (r*b.K v)
  have hl:Continuous l:=continuous_const.min (continuous_const.mul b.hL.cont)
  have hk:Continuous k:=continuous_const.min (continuous_const.mul b.hK.cont)
  have pl:∀v,0≤l v:=fun v=>le_min hR (mul_nonneg hr.le (b.hL.positive v).le)
  have pk:∀v,0≤k v:=fun v=>le_min hR (mul_nonneg hr.le (b.hK.positive v).le)
  change sectionMass u (fun _=>1) (radialSet l 1)≤sectionMass u (fun _=>1) (radialSet k 1)
  rw [p.sec u l hl pl _ continuous_const 1 zero_le_one,p.sec u k hk pk _ continuous_const 1 zero_le_one]
  let c:=if r*threshold≤R then r^(N+3)*b.ε/((N:ℝ)+3) else 0
  have hc:0≤c:=by
    unfold c
    split_ifs
    · exact div_nonneg (mul_nonneg (pow_nonneg hr.le _) b.eps_pos.le) (by positivity)
    · exact le_rfl
  have hp:∀v:Equator u,c*b.w (eqIncl v:Vec (N+4))≤
      primitive (N+2) (fun _=>1) (1*k (eqIncl v))-primitive (N+2) (fun _=>1) (1*l (eqIncl v)) := by
    intro v
    let x:=eqIncl v
    have h:=trunc_interval (m:=N+3) (by omega) (mul_nonneg hr.le (b.hL.positive x).le)
      (mul_nonneg hr.le (b.hK.positive x).le) hR (b.low_scaled hr) (b.high_scaled hr)
    rw [b.scaled_power] at h
    simp only [one_mul,constant_primitive]
    push_cast
    dsimp [c,k,l,x] at *
    split_ifs at h ⊢ with ht
    · have h' := (div_le_div_iff_of_pos_right (show 0<(N:ℝ)+3 by positivity)).mpr h
      -- algebraic rewriting of the common positive denominator
      calc
        _= (r^(N+3)*b.ε*b.w (eqIncl v:Vec (N+4)))/((N:ℝ)+3):=by ring
        _≤_ := by rw [sub_div] at h'; simpa [add_assoc,show (2:ℝ)+1=3 by norm_num] using h'
    · have h' := (div_le_div_iff_of_pos_right (show 0<(N:ℝ)+3 by positivity)).mpr h
      calc
        _=0/((N:ℝ)+3):=by ring
        _≤_:=by rw [sub_div] at h'; simpa [add_assoc,show (2:ℝ)+1=3 by norm_num] using h'
  have iw:Integrable (fun v:Equator u=>b.w (eqIncl v:Vec (N+4))) (p.τ u):=
    eq_integ (b.w_cont.comp (continuous_subtype_val.comp (eqIncl_cont u)))
  have il:Integrable (fun v:Equator u=>primitive (N+2) (fun _=>1) (1*l (eqIncl v))) (p.τ u):=
    equ_integ continuous_const hl 1
  have ik:Integrable (fun v:Equator u=>primitive (N+2) (fun _=>1) (1*k (eqIncl v))) (p.τ u):=
    equ_integ continuous_const hk 1
  have hh:=integral_mono (iw.const_mul c) (ik.sub il) hp
  change (∫ v:Equator u,c*b.w (eqIncl v:Vec (N+4)) ∂p.τ u)≤
    ∫ v:Equator u,primitive (N+2) (fun _=>1) (1*k (eqIncl v))-primitive (N+2) (fun _=>1) (1*l (eqIncl v)) ∂p.τ u at hh
  rw [integral_const_mul,integral_sub ik il] at hh
  unfold equatorial
  linarith [mul_nonneg hc (b.eqsign u)]

end PerturbationPair

end
end MZ
