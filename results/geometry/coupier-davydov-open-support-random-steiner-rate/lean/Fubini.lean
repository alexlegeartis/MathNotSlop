import Fibers
open Set Metric MeasureTheory WithLp
open scoped ENNReal symmDiff RealInnerProductSpace
namespace Steiner
noncomputable section

def sectionIntegral {d : ℕ} (hd : 0<d) (u : Sphere d) (A : Set (E d)) (f : E d → ℝ)
    (z : Cross d) : ℝ := ∫ t in sectionSet hd u A z, f (coord hd u (z,t)) ∂volume

lemma sectionIntegral_eq {d : ℕ} (hd : 0<d) (u : Sphere d) {A : Set (E d)}
    (hA : MeasurableSet A) (f : E d → ℝ) (z : Cross d) :
    sectionIntegral hd u A f z = ∫ t, A.indicator f (coord hd u (z,t)) ∂volume := by
  have hm : Measurable (fun t : ℝ => coord hd u (z,t)) := (coord hd u).measurable.comp (by fun_prop)
  have he : MeasurableSet (sectionSet hd u A z) := hm hA
  rw [sectionIntegral,← integral_indicator he]
  apply integral_congr_ae
  filter_upwards with t
  exact rfl

theorem section_fubini {d : ℕ} (hd : 0<d) (u : Sphere d) {A : Set (E d)}
    (hA : MeasurableSet A) {f : E d → ℝ} (hf : IntegrableOn f A volume) :
    Integrable (sectionIntegral hd u A f) volume ∧
    (∫ z, sectionIntegral hd u A f z ∂volume) = ∫ x in A, f x ∂volume := by
  have h := (coord_preserving hd u).integrable_comp_of_integrable (hf.integrable_indicator hA)
  have he := (coord_preserving hd u).integral_comp' (A.indicator f)
  rw [integral_indicator hA] at he
  change (∫ x, (A.indicator f ∘ coord hd u) x ∂(volume.prod volume)) = _ at he
  rw [integral_prod _ h] at he
  constructor
  · have hh := h.integral_prod_left
    convert hh using 1
    funext z
    exact sectionIntegral_eq hd u hA f z
  · simpa only [sectionIntegral_eq hd u hA, Function.comp_apply] using he

lemma fiberMoment_fubini {d : ℕ} (hd : 0<d) (u : Sphere d) (K : Body d) :
    Integrable (fiberMoment hd u K) volume ∧
    (∫ z, fiberMoment hd u K z ∂volume) = inertia K := by
  exact section_fubini hd u (measurable_car K) (weight_integrable K)

lemma fiberGap_fubini {d : ℕ} (hd : 0<d) (u : Sphere d) (K : Body d) :
    Integrable (fiberGap hd u K) volume ∧
    (∫ z, fiberGap hd u K z ∂volume) = gap K (reflectBody u K) := by
  have hA : MeasurableSet (car K ∆ car (reflectBody u K)) :=
    (measurable_car K).symmDiff (measurable_car _)
  have hf := section_fubini hd u hA
    (integrableOn_const (C:=(1:ℝ)) (finite_gap K (reflectBody u K)))
  have he : sectionIntegral hd u (car K ∆ car (reflectBody u K)) (fun _=>1) =
      fiberGap hd u K := by
    funext z
    unfold sectionIntegral fiberGap
    rw [section_symmDiff,setIntegral_const,smul_eq_mul,mul_one]
  rw [he,setIntegral_const,smul_eq_mul,mul_one] at hf
  exact hf

lemma fiberLoss_fubini {d : ℕ} {R : ℝ} (hd : 0<d) (S : SteinerOp hd R) (u : Sphere d) (K : State d R) :
    Integrable (fiberLoss hd S u K) volume ∧
    (∫ z, fiberLoss hd S u K z ∂volume) = deficit K.val-deficit (S.map (u,K)).val := by
  obtain ⟨h1,h1e⟩ := fiberMoment_fubini hd u K.val
  obtain ⟨h2,h2e⟩ := fiberMoment_fubini hd u (S.map (u,K)).val
  refine ⟨h1.sub h2,?_⟩
  change (∫ z, fiberMoment hd u K.val z - fiberMoment hd u (S.map (u,K)).val z ∂volume) = _
  rw [integral_sub h1 h2,h1e,h2e]
  unfold deficit; ring

def crossMass (d : ℕ) (R : ℝ) : ℝ := volume.real (closedBall (0:Cross d) R)
lemma crossMass_pos {d : ℕ} {R : ℝ} (hR : 0<R) : 0<crossMass d R :=
  ENNReal.toReal_pos (measure_closedBall_pos volume 0 hR).ne' (isCompact_closedBall (0:Cross d) R).measure_lt_top.ne

/-- Integrating the cubic tangent inequality gives the Hölder bound without
assuming integrability of an extra cubic function. -/
theorem fiber_loss_bound {d : ℕ} {R : ℝ} (hd : 0<d) (hR : 1≤R)
    (S : SteinerOp hd R) (u : Sphere d) (K : State d R) :
    0≤deficit K.val-deficit (S.map (u,K)).val ∧
    (gap K.val (reflectBody u K.val))^3 ≤
      32*(crossMass d R)^2*(deficit K.val-deficit (S.map (u,K)).val) := by
  let f := fiberGap hd u K.val
  let g := fiberLoss hd S u K
  let T := closedBall (0:Cross d) R
  let P := crossMass d R
  let V := gap K.val (reflectBody u K.val)
  obtain ⟨hf,hfe⟩ := fiberGap_fubini hd u K.val
  obtain ⟨hg,hge⟩ := fiberLoss_fubini hd S u K
  have hP : 0<P := crossMass_pos (by linarith)
  have hV : 0≤V := measureReal_nonneg
  have hg_nonneg : ∀ z, 0≤g z := fun z => (fiber_pointwise hd S u K z).1
  have hf_nonneg : ∀ z, 0≤f z := fun _ => measureReal_nonneg
  have hfg : ∀ z, (f z)^3≤32*(g z) := fun z => (fiber_pointwise hd S u K z).2
  have hfs : (∫ z in T, f z ∂volume) = V :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => fiberGap_outside hd u K (by linarith) hz)).trans hfe
  have hgs : (∫ z in T, g z ∂volume) = deficit K.val-deficit (S.map (u,K)).val :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => fiberLoss_outside hd S u K (by linarith) hz)).trans hge
  constructor
  · rw [← hgs]
    exact setIntegral_nonneg isClosed_closedBall.measurableSet (fun z _ => hg_nonneg z)
  · let a := V/P
    have ha : 0≤a := div_nonneg hV hP.le
    have hpw (z : Cross d) : 3*a^2*f z ≤ 32*g z + 2*a^3 := by
      have hh := mul_nonneg (sq_nonneg (f z-a)) (show 0≤f z+2*a by linarith [hf_nonneg z])
      linarith [show (f z)^3-3*a^2*f z+2*a^3 = (f z-a)^2*(f z+2*a) by ring,hfg z]
    have hT : volume T≠∞ := (isCompact_closedBall (0:Cross d) R).measure_lt_top.ne
    have hfi : IntegrableOn (fun z=>3*a^2*f z) T volume := hf.integrableOn.const_mul _
    have hgi : IntegrableOn (fun z=>32*g z) T volume := hg.integrableOn.const_mul _
    have hc : IntegrableOn (fun _ : Cross d=>2*a^3) T volume := integrableOn_const hT
    have hint := setIntegral_mono_on hfi (hgi.add hc) isClosed_closedBall.measurableSet (fun z _ => hpw z)
    change (∫ x in T, 3*a^2*f x ∂volume) ≤ (∫ x in T, 32*g x + 2*a^3 ∂volume) at hint
    rw [integral_add hgi hc,integral_const_mul,integral_const_mul,setIntegral_const,
      smul_eq_mul,hfs,hgs] at hint
    change 3*a^2*V≤32*(deficit K.val-deficit (S.map (u,K)).val)+P*(2*a^3) at hint
    have he : V=a*P := by dsimp [a]; field_simp
    have hh := mul_le_mul_of_nonneg_right hint (sq_nonneg P)
    change V^3 ≤ 32*P^2*(deficit K.val-deficit (S.map (u,K)).val)
    rw [he] at hh ⊢
    nlinarith only [hh]

theorem loss_dist {d : ℕ} {R : ℝ} (hd : 0<d) (hR : 1≤R)
    (S : SteinerOp hd R) (u : Sphere d) (K : State d R) :
    let k := (cvol d R)^3/(32*(crossMass d R)^2)
    0<k ∧ k*(dist K.val (reflectBody u K.val))^(3*d) ≤
      deficit K.val-deficit (S.map (u,K)).val := by
  dsimp
  have hp := crossMass_pos (d:=d) (show 0<R by linarith)
  have hcv := cvol_pos d hR
  refine ⟨div_pos (pow_pos hcv _) (by positivity),?_⟩
  have hl := volume_gap_const hd hR K.property (reflect_good u K.property)
  have hl3 := pow_le_pow_left₀ (mul_nonneg hcv.le (pow_nonneg dist_nonneg _)) hl 3
  have h := hl3.trans (fiber_loss_bound hd hR S u K).2
  rw [mul_pow,← pow_mul,Nat.mul_comm d 3] at h
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (show 0<32*(crossMass d R)^2 by positivity)).2 (by simpa [mul_comm,mul_left_comm,mul_assoc] using h)

end
end Steiner
