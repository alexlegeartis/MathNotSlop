import CylinderGeom
import Polar

namespace MZ
open Real MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology InnerProductSpace Pointwise
noncomputable section

/-- Two established geometric results (Schneider 1993 Th.3.3.1 +
positive-curvature regularization; Zvavitch arXiv:math/0406406v1,
Prop.2 pp9–10 with density one). The perturbation is general for
ANY smooth even function and ANY smooth positively curved body.
It includes the ordinary uniform closeness, not any sign or measure
claim. The similarity assertion is the elementary curvature scaling
rule. No special cylinder/kernel/volume comparison is assumed. -/
structure GeometryInputs (N:ℕ) : Prop where
  approximation : ∀ ρ:Radius (N+4), Continuous ρ → (∀ v,0<ρ v) →
    (∀ v,ρ (opp v)=ρ v) → Body (radialSet ρ 1) →
    ∀ η>0, ∃ L:Radius (N+4), StrongRadial L ∧ ∀ v,|L v-ρ v|<η
  perturbation : ∀ L:Radius (N+4), StrongRadial L →
    ∀ w:Vec (N+4)→ℝ, ContDiff ℝ ∞ w → (∀x,w (-x)=w x) →
    ∀ η>0, ∃ ε>0, ∃ K:Radius (N+4), StrongRadial K ∧
      (∀ v,K v^(N+3)=L v^(N+3)+ε*w (v:Vec (N+4))) ∧
      (∀ v,|K v-L v|<η)
  similarity : ∀ ρ:Radius (N+4), StrongRadial ρ → ∀ r>0,
    StrongRadial (fun v=>r*ρ v)

structure AngularWitness {N:ℕ} (d:PolarData N) (a:Sphere (N+4)) where
  w : Vec (N+4)→ℝ
  smooth : ContDiff ℝ ∞ w
  even : ∀x,w (-x)=w x
  eqsign : ∀u:Sphere (N+4), 0≤∫ v,w (eqIncl v:Vec (N+4)) ∂d.τ u
  cyl_gap : (∫ v,w (v:Vec (N+4))*cylRadius a v ∂d.σ)<0
  margin : ℝ
  margin_pos : 0<margin
  pos_low : ∀ v:Sphere (N+4), 0<w (v:Vec (N+4)) → cylRadius a v<threshold-margin
  neg_high : ∀ v:Sphere (N+4), w (v:Vec (N+4))<0 → threshold+margin<cylRadius a v

theorem angularWitness_exists {N:ℕ} (hN:0<N) (p:PolarData N) (a:Sphere (N+4)) :
    Nonempty (AngularWitness p a) := by
  obtain ⟨sw⟩:=softWitness_exists hN
  let w:=axialExt a sw.w0
  have hw:∀ v:Sphere (N+4), w (v:Vec (N+4))=sw.w0 (latitude a v):=
    fun v=>axial_eq_latitude a v (fun z hz=>sw.zero_out z (Or.inl hz))
  refine ⟨⟨w,axial_smooth a sw.smooth,axial_even a sw.w0,?_,?_,sw.margin,sw.margin_pos,?_,?_⟩⟩
  · intro u
    let s:=spread a u
    have hs:0≤s:=(spread_bounds a u).1
    have hs1:s≤1:=(spread_bounds a u).2
    rcases hs.eq_or_lt with he|hpos
    · have hzero:∀v:Equator u,w (eqIncl v:Vec (N+4))=0:=by
        intro v
        rw [hw,spread_zero a u he.symm]
        exact sw.zero_out 0 (Or.inl le_rfl)
      simp [hzero]
    · have hc:=p.lat_equator a u sw.w0 sw.smooth.continuous sw.zero_out s rfl hpos
      simp_rw [hw]
      rw [hc]
      exact mul_nonneg (div_nonneg p.cEq_pos.le (pow_nonneg (Real.sqrt_nonneg _) _)) (sw.equator s hs1)
  · simp_rw [hw,cylRadius]
    have hc:=p.lat_ambient a (fun z=>sw.w0 z*rho0 z) (sw.smooth.continuous.mul rho0_cont)
      (fun z hz=>by rw [sw.zero_out z hz,zero_mul])
    -- same pointwise product with the actual base latitude density
    change (∫ v,(fun z=>sw.w0 z*rho0 z) (latitude a v) ∂p.σ)<0
    rw [hc]
    have he:(fun z=>sw.w0 z*rho0 z*sphereWeight N z)=(fun z=>sw.w0 z*H N z):=by
      funext z; unfold H; ring
    rw [he]
    exact mul_neg_of_pos_of_neg p.cAmb_pos sw.gap
  · intro v hv
    rw [hw] at hv
    exact sw.pos_low _ hv
  · intro v hv
    rw [hw] at hv
    exact sw.neg_high _ hv

/-- Uniform perturbation estimate for any continuous pairing on a
compact space of finite measure. -/
theorem pairing_upper {n:ℕ} {σ:Measure (Sphere n)} [IsFiniteMeasure σ]
    {w l k:Radius n} (hw:Continuous w) (hl:Continuous l) (hk:Continuous k)
    {δ:ℝ} (hd:∀v,|k v-l v|≤δ) :
    (∫ v,w v*k v ∂σ)≤(∫ v,w v*l v ∂σ)+δ*(∫ v,|w v| ∂σ) := by
  have h1:Integrable (fun v=>w v*l v) σ:=sphere_integ (hw.mul hl)
  have h2:=sphere_integ (σ:=σ) hw.abs
  have h3:Integrable (fun v=>w v*k v) σ:=sphere_integ (hw.mul hk)
  have he:∀v,w v*k v≤w v*l v+δ*|w v|:=by
    intro v
    have ha:=le_abs_self (w v*(k v-l v))
    rw [abs_mul] at ha
    have hb:=mul_le_mul_of_nonneg_left (hd v) (abs_nonneg (w v))
    nlinarith
  have hh:=integral_mono h3 (h1.add (h2.const_mul δ)) he
  -- Pointwise addition and scalar multiplication of the integrable functions.
  change (∫ v,w v*k v ∂σ)≤∫ v,(fun v=>w v*l v) v+(fun v=>δ*|w v|) v ∂σ at hh
  rw [integral_add h1 (h2.const_mul δ),integral_const_mul] at hh
  exact hh

/-- Choose one common smooth approximant of the actual cylinder, then
a uniformly close small smooth power perturbation. All signs and
strict volume pairing are preserved by explicit estimates. -/
structure PerturbationPair {N:ℕ} (p:PolarData N) where
  L : Radius (N+4)
  K : Radius (N+4)
  hL : StrongRadial L
  hK : StrongRadial K
  w : Vec (N+4)→ℝ
  w_cont : Continuous w
  eqsign : ∀ u:Sphere (N+4),0≤∫ v,w (eqIncl v:Vec (N+4)) ∂p.τ u
  ε : ℝ
  eps_pos : 0<ε
  power_eq : ∀v:Sphere (N+4), K v^(N+3)=L v^(N+3)+ε*w (v:Vec (N+4))
  pos_low : ∀v:Sphere (N+4),0<w (v:Vec (N+4))→L v<threshold ∧ K v<threshold
  neg_high : ∀v:Sphere (N+4),w (v:Vec (N+4))<0→threshold<L v ∧ threshold<K v
  δ : ℝ
  δ_pos : 0<δ
  close : ∀v,|K v-L v|≤δ
  pair_gap : (∫ v,w (v:Vec (N+4))*L v ∂p.σ)+δ*(∫ v,|w (v:Vec (N+4))| ∂p.σ)<0

/-- Elementary control of a strict negative pairing by margin/2 and
strictly positive denominator M+1, even if M=0. -/
theorem choose_tol {g M d:ℝ} (hg:g<0) (hM:0≤M) (hd:0<d) :
    ∃ η>0, η≤d/2 ∧ g+η*M<0 := by
  let η:=min (d/2) (-g/(2*(M+1)))
  have hη:0<η:=lt_min (by positivity) (div_pos (neg_pos.mpr hg) (by linarith))
  have hη1:η≤d/2:=min_le_left ..
  have hη2:η≤ -g/(2*(M+1)):=min_le_right ..
  have he:η*(2*(M+1))≤ -g:=(le_div_iff₀ (by linarith)).mp hη2
  exact ⟨η,hη,hη1,by nlinarith [mul_nonneg hη.le hM]⟩

theorem perturbationPair_exists {N:ℕ} (hN:0<N) (p:PolarData N) (geo:GeometryInputs N)
    (a:Sphere (N+4)) : Nonempty (PerturbationPair p) := by
  letI:=p.σfinite
  obtain ⟨aw⟩:=angularWitness_exists hN p a
  let w:Radius (N+4):=fun v=>aw.w (v:Vec (N+4))
  have hw:Continuous w:=aw.smooth.continuous.comp continuous_subtype_val
  let M:ℝ:=∫ v,|w v| ∂p.σ
  have hM:0≤M:=integral_nonneg (fun _=>abs_nonneg _)
  let g:ℝ:=∫ v,w v*cylRadius a v ∂p.σ
  have hg:g<0:=aw.cyl_gap
  obtain ⟨η,hη,hηm,hηg⟩:=choose_tol hg hM aw.margin_pos
  obtain ⟨L,hL,hLc⟩:=geo.approximation (cylRadius a) (cyl_cont a) (cyl_pos a) (cyl_even a) (cylinder_body a) η hη
  let gL:ℝ:=∫ v,w v*L v ∂p.σ
  have hgL:gL<0:=lt_of_le_of_lt (pairing_upper hw (cyl_cont a) hL.cont (fun v=>(hLc v).le)) hηg
  obtain ⟨δ,hδ,hδm,hδg⟩:=choose_tol hgL hM (div_pos aw.margin_pos (show (0:ℝ)<2 by norm_num))
  obtain ⟨ε,hε,K,hK,hpow,hKc⟩:=geo.perturbation L hL aw.w aw.smooth aw.even δ hδ
  refine ⟨⟨L,K,hL,hK,aw.w,aw.smooth.continuous,aw.eqsign,ε,hε,hpow,?_,?_,δ,hδ,fun v=>(hKc v).le,hδg⟩⟩
  · intro v hv
    have ha:=aw.pos_low v hv
    have hb: L v-cylRadius a v<η:=(abs_lt.mp (hLc v)).2
    have hc: K v-L v<δ:=(abs_lt.mp (hKc v)).2
    exact ⟨by linarith,by linarith⟩
  · intro v hv
    have ha:=aw.neg_high v hv
    have hb: -η<L v-cylRadius a v:=(abs_lt.mp (hLc v)).1
    have hc: -δ<K v-L v:=(abs_lt.mp (hKc v)).1
    exact ⟨by linarith,by linarith⟩

end
end MZ
