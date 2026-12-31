import Angular

namespace MZ
open Real MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology InnerProductSpace Pointwise
noncomputable section

namespace PerturbationPair
variable {N:ℕ} {p:PolarData N} (b:PerturbationPair p)

/-- The next-power inequality integrated over actual surface measure:
strict ambient ordinary volume reversal, without differentiating
under the integral sign. -/
theorem volume_reverse :
    ambientMass (fun _=>1) (radialSet b.K 1)<ambientMass (fun _=>1) (radialSet b.L 1) := by
  letI:=p.σfinite
  rw [p.amb b.K b.hK.cont (fun v=>(b.hK.positive v).le) _ continuous_const 1 zero_le_one,
    p.amb b.L b.hL.cont (fun v=>(b.hL.positive v).le) _ continuous_const 1 zero_le_one]
  let c:=b.ε/((N:ℝ)+3)
  have hc:0<c:=div_pos b.eps_pos (by positivity)
  have hp:∀v:Sphere (N+4),
    primitive (N+3) (fun _=>1) (1*b.K v)-primitive (N+3) (fun _=>1) (1*b.L v)≤
      c*(b.w (v:Vec (N+4))*b.L v+b.δ*|b.w (v:Vec (N+4))|):=by
    intro v
    have hh:=volume_interval (m:=N+2) (b.hL.positive v).le (b.hK.positive v).le (b.close v)
    change primitive (N+3) (fun _=>1) (b.K v)-primitive (N+3) (fun _=>1) (b.L v)≤
      (b.L v*(b.K v^(N+3)-b.L v^(N+3))+b.δ*|b.K v^(N+3)-b.L v^(N+3)|)/(((N+2:ℕ):ℝ)+1) at hh
    have hd:b.K v^(N+3)-b.L v^(N+3)=b.ε*b.w (v:Vec (N+4)):=by rw [b.power_eq]; ring
    rw [hd,abs_mul,abs_of_pos b.eps_pos] at hh
    push_cast at hh
    simp only [one_mul]
    calc
      _≤_:=hh
      _=_:=by dsimp [c]; ring
  have hw:Continuous (fun v:Sphere (N+4)=>b.w (v:Vec (N+4))):=b.w_cont.comp continuous_subtype_val
  have iw:Integrable (fun v:Sphere (N+4)=>b.w (v:Vec (N+4))*b.L v) p.σ:=
    sphere_integ (hw.mul b.hL.cont)
  have ia:Integrable (fun v:Sphere (N+4)=>|b.w (v:Vec (N+4))|) p.σ:=sphere_integ hw.abs
  have il:Integrable (fun v:Sphere (N+4)=>primitive (N+3) (fun _=>1) (1*b.L v)) p.σ:=
    ang_integ continuous_const b.hL.cont 1
  have ik:Integrable (fun v:Sphere (N+4)=>primitive (N+3) (fun _=>1) (1*b.K v)) p.σ:=
    ang_integ continuous_const b.hK.cont 1
  have hh:=integral_mono (ik.sub il) ((iw.add (ia.const_mul b.δ)).const_mul c) hp
  change (∫ v,primitive (N+3) (fun _=>1) (1*b.K v)-primitive (N+3) (fun _=>1) (1*b.L v) ∂p.σ)≤
    ∫ v,c*(b.w (v:Vec (N+4))*b.L v+b.δ*|b.w (v:Vec (N+4))|) ∂p.σ at hh
  rw [integral_sub ik il,integral_const_mul,integral_add iw (ia.const_mul b.δ),integral_const_mul] at hh
  unfold angular
  linarith [mul_neg_of_pos_of_neg hc b.pair_gap]

end PerturbationPair

/-- Elementary polar rescaling bounds near the origin. No assumption
of finite total density mass at infinity is used. -/
theorem mass_bounds {N:ℕ} (p:PolarData N) (ρ:Radius (N+4)) (hρ:Continuous ρ)
    (hpos:∀v,0≤ρ v) (φ:Density) {t η:ℝ} (ht:0<t)
    (hnear:∀v (x:ℝ),0≤x→x≤t*ρ v→|φ.f x-φ.f 0|≤η) :
    (φ.f 0-η)*t^(N+4)*ambientMass (fun _=>1) (radialSet ρ 1)
      ≤ambientMass φ.f (radialSet ρ t) ∧
    ambientMass φ.f (radialSet ρ t)≤
      (φ.f 0+η)*t^(N+4)*ambientMass (fun _=>1) (radialSet ρ 1) := by
  letI:=p.σfinite
  rw [p.amb ρ hρ hpos _ continuous_const 1 zero_le_one,p.amb ρ hρ hpos φ.f φ.cont t ht.le]
  let cL:ℝ:=(φ.f 0-η)*t^(N+4)
  let cU:ℝ:=(φ.f 0+η)*t^(N+4)
  have hc:=φ.cont.mul (continuous_id.pow (N+3))
  have hpt:∀v:Sphere (N+4), cL*primitive (N+3) (fun _=>1) (1*ρ v)≤
      primitive (N+3) φ.f (t*ρ v) ∧
      primitive (N+3) φ.f (t*ρ v)≤cU*primitive (N+3) (fun _=>1) (1*ρ v):=by
    intro v
    have htx:0≤t*ρ v:=mul_nonneg ht.le (hpos v)
    have hcl:Continuous (fun x:ℝ=>(φ.f 0-η)*x^(N+3)):=continuous_const.mul (continuous_id.pow _)
    have hcu:Continuous (fun x:ℝ=>(φ.f 0+η)*x^(N+3)):=continuous_const.mul (continuous_id.pow _)
    have hl:=intervalIntegral.integral_mono_on htx
      (hcl.intervalIntegrable (μ:=volume) 0 (t*ρ v)) (hc.intervalIntegrable (μ:=volume) 0 (t*ρ v))
      (fun x hx=>mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hnear v x hx.1 hx.2)).1]) (pow_nonneg hx.1 _))
    have hu:=intervalIntegral.integral_mono_on htx
      (hc.intervalIntegrable (μ:=volume) 0 (t*ρ v)) (hcu.intervalIntegrable (μ:=volume) 0 (t*ρ v))
      (fun x hx=>mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hnear v x hx.1 hx.2)).2]) (pow_nonneg hx.1 _))
    change primitive (N+3) (fun _=>φ.f 0-η) (t*ρ v)≤primitive (N+3) φ.f (t*ρ v) at hl
    change primitive (N+3) φ.f (t*ρ v)≤primitive (N+3) (fun _=>φ.f 0+η) (t*ρ v) at hu
    simp only [one_mul,constant_primitive,mul_pow,one_mul] at hl hu ⊢
    dsimp [cL,cU]
    constructor
    · convert hl using 1 <;> ring
    · convert hu using 1 <;> ring
  have i0:Integrable (fun v:Sphere (N+4)=>primitive (N+3) (fun _=>1) (1*ρ v)) p.σ:=
    ang_integ continuous_const hρ 1
  have iφ:Integrable (fun v:Sphere (N+4)=>primitive (N+3) φ.f (t*ρ v)) p.σ:=
    ang_integ φ.cont hρ t
  have hL:=integral_mono (i0.const_mul cL) iφ (fun v=>(hpt v).1)
  have hU:=integral_mono iφ (i0.const_mul cU) (fun v=>(hpt v).2)
  change (∫ v,cL*primitive (N+3) (fun _=>1) (1*ρ v) ∂p.σ)≤_ at hL
  change _≤∫ v,cU*primitive (N+3) (fun _=>1) (1*ρ v) ∂p.σ at hU
  rw [integral_const_mul] at hL hU
  exact ⟨hL,hU⟩

theorem mass_one_nonneg {N:ℕ} (p:PolarData N) {ρ:Radius (N+4)}
    (hρ:Continuous ρ) (hr:∀v,0≤ρ v) : 0≤ambientMass (fun _=>1) (radialSet ρ 1) := by
  rw [p.amb ρ hρ hr _ continuous_const 1 zero_le_one]
  unfold angular
  apply integral_nonneg
  intro v
  change 0≤primitive (N+3) (fun _=>1) (1*ρ v)
  rw [constant_primitive,one_mul,one_mul]
  exact div_nonneg (pow_nonneg (hr v) _) (by positivity)

/-- Strict ambient reversal at some common positive scale follows
from the actual bounded radii and only continuity/positivity at zero. -/
theorem small_scale_reversal {N:ℕ} {p:PolarData N} (b:PerturbationPair p) (φ:Density) :
    ∃ t>0, ambientMass φ.f (radialSet b.K t)<ambientMass φ.f (radialSet b.L t) := by
  let VK:=ambientMass (fun _=>1) (radialSet b.K 1)
  let VL:=ambientMass (fun _=>1) (radialSet b.L 1)
  have hRev:VK<VL:=b.volume_reverse
  have hK0:0≤VK:=mass_one_nonneg p b.hK.cont (fun v=>(b.hK.positive v).le)
  have hL0:0≤VL:=mass_one_nonneg p b.hL.cont (fun v=>(b.hL.positive v).le)
  have hφ:0<φ.f 0:=φ.pos 0 le_rfl
  have hg:φ.f 0*(VK-VL)<0:=mul_neg_of_pos_of_neg hφ (sub_neg.mpr hRev)
  obtain ⟨η,hη,_,hηg⟩:=choose_tol hg (add_nonneg hK0 hL0) (show (0:ℝ)<1 by norm_num)
  have hsep:(φ.f 0+η)*VK<(φ.f 0-η)*VL:=by nlinarith
  obtain ⟨MK,hMK⟩:=(isCompact_range b.hK.cont).bddAbove
  obtain ⟨ML,hML⟩:=(isCompact_range b.hL.cont).bddAbove
  let B:=max (max MK ML) 1
  have hB:0<B:=(show (0:ℝ)<1 by norm_num).trans_le (le_max_right ..)
  have hKB:∀v,b.K v≤B:=fun v=>(hMK ⟨v,rfl⟩).trans ((le_max_left ..).trans (le_max_left ..))
  have hLB:∀v,b.L v≤B:=fun v=>(hML ⟨v,rfl⟩).trans ((le_max_right ..).trans (le_max_left ..))
  obtain ⟨δ,hδ,hnear⟩:=Metric.continuousAt_iff.mp (φ.cont.continuousAt (x:=0)) η hη
  let t:=δ/(2*B)
  have ht:0<t:=div_pos hδ (by positivity)
  have htB:t*B=δ/2:=by dsimp [t]; field_simp [hB.ne']
  have hb:∀ (x:ℝ),0≤x→x≤t*B→|φ.f x-φ.f 0|≤η:=by
    intro x h0 hx
    have hh:dist x 0<δ:=by rw [Real.dist_eq,sub_zero,abs_of_nonneg h0]; rw [htB] at hx; linarith
    have hh':=hnear hh
    simpa [Real.dist_eq] using hh'.le
  have hKnear:∀ v (x:ℝ),0≤x→x≤t*b.K v→|φ.f x-φ.f 0|≤η:=
    fun v x h0 hh=>hb x h0 (hh.trans (mul_le_mul_of_nonneg_left (hKB v) ht.le))
  have hLnear:∀ v (x:ℝ),0≤x→x≤t*b.L v→|φ.f x-φ.f 0|≤η:=
    fun v x h0 hh=>hb x h0 (hh.trans (mul_le_mul_of_nonneg_left (hLB v) ht.le))
  have hupper:ambientMass φ.f (radialSet b.K t)≤(φ.f 0+η)*t^(N+4)*VK:=
    (mass_bounds p b.K b.hK.cont (fun v=>(b.hK.positive v).le) φ ht hKnear).2
  have hlower:(φ.f 0-η)*t^(N+4)*VL≤ambientMass φ.f (radialSet b.L t):=
    (mass_bounds p b.L b.hL.cont (fun v=>(b.hL.positive v).le) φ ht hLnear).1
  have hstrict:=mul_lt_mul_of_pos_left hsep (pow_pos ht (N+4))
  exact ⟨t,ht,by nlinarith⟩

end
end MZ
