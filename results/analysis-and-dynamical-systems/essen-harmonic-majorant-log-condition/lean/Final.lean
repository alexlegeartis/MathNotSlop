import Cylinder
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Complex Real Set Filter MeasureTheory InnerProductSpace
open scoped Topology ENNReal
namespace Essen

/-- Nevanlinna counting function at radius one excluding the center.
For a holomorphic covering all multiplicities are one. The single
value at v=0 is irrelevant because its log+ weight is zero. -/
def nevanlinnaOne (f:ℂ→ℂ) (v:ℝ):ℝ≥0∞ := by
  classical
  exact ∑' z:ℂ, if z∈disk ∧ f z=I*(v:ℂ) ∧ z≠0 then ENNReal.ofReal (-Real.log ‖z‖) else 0

/-- Radius-one count with its genuine infinite central summand. A
noncritical holomorphic covering has multiplicity one at every preimage. -/
def radiusOneCount (f:ℂ→ℂ) (v:ℝ):ℝ≥0∞ := by
  classical
  exact ∑' z:ℂ, if z∈disk ∧ f z=I*(v:ℂ) then
    (if z=0 then ⊤ else ENNReal.ofReal (-Real.log ‖z‖)) else 0

def countWeight (v:ℝ):ℝ≥0∞:=ENNReal.ofReal (max (Real.log |v|) 0)

lemma count_weight_eq {f:ℂ→ℂ} (h0:f 0=0) (v:ℝ) :
    radiusOneCount f v*countWeight v=nevanlinnaOne f v*countWeight v := by
  classical
  by_cases hv:v=0
  · subst v; simp [countWeight]
  · congr 1
    unfold radiusOneCount nevanlinnaOne
    apply tsum_congr
    intro z
    by_cases hz:z=0
    · subst z
      have hi:I*(v:ℂ)≠0:=mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hv)
      simp [h0,hi.symm]
    · simp [hz]

def Eq38 (f:ℂ→ℂ):Prop :=
  (∫⁻ v:ℝ,radiusOneCount f v * countWeight v) < ⊤

lemma Eq38_center_convention {f:ℂ→ℂ} (h0:f 0=0) :
    Eq38 f ↔ (∫⁻ v:ℝ,nevanlinnaOne f v*countWeight v)<⊤ := by
  unfold Eq38
  have he:(fun v:ℝ=>radiusOneCount f v*countWeight v)=
      (fun v:ℝ=>nevanlinnaOne f v*countWeight v):=funext (count_weight_eq h0)
  rw [he]

def RadialPhiBound (f:ℂ→ℂ):Prop :=
  ∃ M:ℝ,∀ r:ℝ,0 < r → r < 1 → circleAverage (fun z=>Phi (f z).re) 0 r≤M

/-- Three prior classical facts, explicit as typed hypotheses:
holomorphic pullback of harmonic functions; Essén 1990 Theorem 2(b)
(planar instance); Essén–Shea–Stanton 1985 Theorem 1 (Hayman–Lingham
Problem 3.31 Theorem 2) combined with the classical convex Hardy
boundary/radial-mean equivalence. For the latter we require no
critical points, as in any conformal or universal covering map. -/
structure KnownPlanar where
  pullback : ∀ (f:ℂ→ℂ) (U:Set ℂ) (H:ℂ→ℝ),
    DifferentiableOn ℂ f disk→MapsTo f disk U→HarmonicOnNhd H U→HarmonicOnNhd (H∘f) disk
  essen : ∀ (U:Set ℂ) (v:ℂ→ℝ),IsOpen U→IsConnected U→UnboundedNorm U→
    LeastMajorant U absRe v→LinearGrowth U v→HarmonicMajorant U norm→HarmonicMajorant U logRe
  ess : ∀ (f:ℂ→ℂ),H1 f→f 0=0→(∀ z∈disk,deriv f z≠0)→
    (RadialPhiBound f ↔ Eq38 f)

lemma radial_bound_of_majorant (P:KnownPlanar) {f:ℂ→ℂ} {U:Set ℂ}
    (hf:DifferentiableOn ℂ f disk) (hm:MapsTo f disk U)
    {φ:ℂ→ℝ} (hc:Continuous φ) (hMaj:HarmonicMajorant U φ):
    ∃ M:ℝ,∀ r:ℝ,0 < r → r < 1 → circleAverage (φ∘f) 0 r≤M := by
  obtain ⟨H,hH,hbound⟩:=hMaj
  have hh:=P.pullback f U H hf hm hH
  refine ⟨H (f 0),?_⟩
  intro r hr hr1
  have hsub:Metric.closedBall (0:ℂ) |r|⊆disk:=by
    rw [abs_of_pos hr]; exact Metric.closedBall_subset_ball hr1
  have hhr:HarmonicOnNhd (H∘f) (Metric.closedBall 0 |r|):=hh.mono hsub
  have he:=hhr.circleAverage_eq
  change circleAverage (φ∘f) 0 r ≤ (H∘f) 0
  rw [←he]
  apply circleAverage_mono
  · exact ((hc.comp_continuousOn hf.continuousOn).mono (Metric.sphere_subset_closedBall.trans hsub)).circleIntegrable'
  · exact (hhr.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable'
  · intro z hz
    exact hbound (f z) (hm (hsub (Metric.sphere_subset_closedBall hz)))

/-- General implication in the precise planar setup of Problem 3.31(a).
The argument in fact works for every holomorphic onto map with no
critical points from the disk, so includes universal coverings. -/
theorem planar_implication (P:KnownPlanar) {U:Set ℂ} {f:ℂ→ℂ} {v:ℂ→ℝ}
    (hU:IsOpen U) (hconn:IsConnected U) (hunb:UnboundedNorm U)
    (hf:DifferentiableOn ℂ f disk) (hm:MapsTo f disk U) (h0:f 0=0)
    (hd:∀ z∈disk,deriv f z≠0) (hleast:LeastMajorant U absRe v)
    (hnorm:HarmonicMajorant U norm) (hg:LinearGrowth U v) :
    Eq38 f := by
  have hh1:H1 f:=⟨hf,radial_bound_of_majorant P hf hm continuous_norm hnorm⟩
  have hlog:=P.essen U v hU hconn hunb hleast hg hnorm
  have hrad:RadialPhiBound f:=radial_bound_of_majorant P hf hm
    (Phi_cont.comp Complex.continuous_re) hlog
  exact (P.ess f hh1 h0 hd).mp hrad

theorem family_eq38 (P:KnownPlanar) (K:KnownHardyPoisson) {p C:ℝ} (h:Good p C)
    (Conf:ConformalImage (F p C)) (hp:2<p):Eq38 (F p C) := by
  have hlog:=(planar_log_threshold K h Conf).mpr hp
  exact (P.ess _ (F_H1 h) (F_zero p C) (fun z hz=>F_deriv_ne h hz)).mp
    (radial_bound_of_majorant P (F_holomorphic h) (fun z hz=>mem_image_of_mem _ hz)
      (Phi_cont.comp Complex.continuous_re) hlog)

/-- Strictness witnessed by p=3 and the explicit principal-logarithm map. -/
theorem planar_strict (O:KnownConformal) (K:KnownHardyPoisson) (P:KnownPlanar) :
    ∃ (f:ℂ→ℂ) (U:Set ℂ) (v:ℂ→ℝ),
      U=f '' disk ∧ f 0=0 ∧ DifferentiableOn ℂ f disk ∧ InjOn f disk ∧
      (∀ z∈disk,deriv f z≠0) ∧ IsOpen U ∧ IsConnected U ∧ U≠univ ∧ UnboundedNorm U ∧
      H1 f ∧ HarmonicMajorant U norm ∧ LeastMajorant U absRe v ∧
      Eq38 f ∧ HarmonicMajorant U logRe ∧ ¬LinearGrowth U v := by
  let p:ℝ:=3
  let C:=Real.exp (8*Real.pi*p+4)
  have h:Good p C:=good_choice (by norm_num [p])
  obtain ⟨Conf⟩:=family_conformal O h
  exact ⟨F p C,D p C,ψ p C Conf,rfl,F_zero p C,F_holomorphic h,F_injOn h,
    fun z hz=>F_deriv_ne h hz,Conf.op,Conf.conn,Conf.proper,D_unbounded h,
    F_H1 h,planar_norm_majorant h Conf,planar_least K h Conf,family_eq38 P K h Conf (by norm_num [p]),
    (planar_log_threshold K h Conf).mpr (by norm_num [p]),XR_not_linear K h Conf⟩

/-- Rank-23 primary family, all p>1 and every dimension m+2≥2.
The exact p=2 endpoint is included. Both the true log-majorant regime
and the false one coexist with failure of linear least-majorant growth. -/
theorem full_family (O:KnownConformal) (K:KnownHardyPoisson)
    (J:KnownCylinderGeometry) (B:KnownBrownian) {p C:ℝ} (h:Good p C) (m:ℕ) :
    ∃ v:E m→ℝ, IsOpen (cylinder m (D p C)) ∧ IsConnected (cylinder m (D p C)) ∧
      UnboundedNorm (cylinder m (D p C)) ∧ (0:E m)∈cylinder m (D p C) ∧
      HarmonicMajorant (cylinder m (D p C)) norm ∧
      LeastMajorant (cylinder m (D p C)) (fun X=>|firstCoord X|) v ∧
      ¬LinearGrowth (cylinder m (D p C)) v ∧
      (HarmonicMajorant (cylinder m (D p C)) (fun X=>Phi (firstCoord X)) ↔ 2<p) := by
  obtain ⟨Conf⟩:=family_conformal O h
  obtain ⟨Law⟩:=B (F p C) (boundary p C) Conf m
  have h0:(0:E m)∈cylinder m (D p C):=by
    change plane (0:E m)∈D p C
    simpa [plane] using D_zero p C
  exact ⟨cylψ p C Conf,cylinder_open Conf.op,J.connected m _ Conf.conn,cyl_unbounded (D_unbounded h),h0,
    cylinder_norm _ _ Conf Law (F_H1 h),cyl_least J K h Conf Law,cyl_not_linear K h Conf m,
    cyl_log_threshold J K h Conf Law⟩

/-- Essén Remark 2 (existence, and linear growth is not necessary) and
Problem 3.31(b), in exactly every integer Euclidean dimension n≥2. -/
theorem all_dimensions (O:KnownConformal) (K:KnownHardyPoisson)
    (J:KnownCylinderGeometry) (B:KnownBrownian) :
    ∀ m:ℕ,∃ U₁ U₂:Set (E m),∃ v₁ v₂:E m→ℝ,
      IsOpen U₁ ∧ IsConnected U₁ ∧ UnboundedNorm U₁ ∧ (0:E m)∈U₁ ∧ HarmonicMajorant U₁ norm ∧
      LeastMajorant U₁ (fun X=>|firstCoord X|) v₁ ∧ ¬LinearGrowth U₁ v₁ ∧
      ¬HarmonicMajorant U₁ (fun X=>Phi (firstCoord X)) ∧
      IsOpen U₂ ∧ IsConnected U₂ ∧ UnboundedNorm U₂ ∧ (0:E m)∈U₂ ∧ HarmonicMajorant U₂ norm ∧
      LeastMajorant U₂ (fun X=>|firstCoord X|) v₂ ∧ ¬LinearGrowth U₂ v₂ ∧
      HarmonicMajorant U₂ (fun X=>Phi (firstCoord X)) := by
  intro m
  let C₁:=Real.exp (8*Real.pi*2+4)
  let C₂:=Real.exp (8*Real.pi*3+4)
  have h₁:Good 2 C₁:=good_choice (by norm_num)
  have h₂:Good 3 C₂:=good_choice (by norm_num)
  obtain ⟨v₁,ho₁,hc₁,hu₁,hz₁,hn₁,hl₁,hg₁,hh₁⟩:=full_family O K J B h₁ m
  obtain ⟨v₂,ho₂,hc₂,hu₂,hz₂,hn₂,hl₂,hg₂,hh₂⟩:=full_family O K J B h₂ m
  exact ⟨cylinder m (D 2 C₁),cylinder m (D 3 C₂),v₁,v₂,ho₁,hc₁,hu₁,hz₁,hn₁,hl₁,hg₁,
    fun H=>by have :=hh₁.mp H; norm_num at this,ho₂,hc₂,hu₂,hz₂,hn₂,hl₂,hg₂,hh₂.mpr (by norm_num)⟩

#print axioms Eq38_center_convention
#print axioms full_family
#print axioms all_dimensions
#print axioms planar_implication
#print axioms planar_strict
end Essen
