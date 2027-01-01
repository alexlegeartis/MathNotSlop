import Haar
import PairRot
import Common
import NearChord
import AffineClosed
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
namespace Hoehner
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace RealInnerProductSpace ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (H : HaarData E)
local instance : IsProbabilityMeasure H.ρ := H.probR
local instance : IsProbabilityMeasure H.σ := H.probS

/-- The selected fixed-angle pair, transported back by the sampled orthogonal
map, has parallel difference for Haar almost every map. -/
def pairAE (X : U E → E) (a b : U E) : Prop :=
  ∀ᵐ R ∂H.ρ, ∃ t : ℝ, back X a R-back X b R=t • ((a:E)-(b:E))

lemma pair_transport {X : U E → E} {a b u v : U E} (hp : pairAE H X a b)
    (he : ⟪(u:E),(v:E)⟫_ℝ=⟪(a:E),(b:E)⟫_ℝ) : pairAE H X u v := by
  obtain ⟨Q,hQa,hQb⟩ := pair_rot a b u v he.symm
  have h := (H.right Q).quasiMeasurePreserving.ae hp
  filter_upwards [h] with R hR
  obtain ⟨t,ht⟩ := hR
  have ha : rotateUnit (Q.trans R) a = rotateUnit R u := by
    apply Subtype.ext
    change R (Q (a:E))=R (u:E)
    exact congrArg R (congrArg Subtype.val hQa)
  have hb : rotateUnit (Q.trans R) b = rotateUnit R v := by
    apply Subtype.ext
    change R (Q (b:E))=R (v:E)
    exact congrArg R (congrArg Subtype.val hQb)
  unfold back at ht
  rw [ha,hb] at ht
  have hh := congrArg Q ht
  change Q (Q.symm (R.symm (X (rotateUnit R u)))-Q.symm (R.symm (X (rotateUnit R v)))) = Q (t • ((a:E)-(b:E))) at hh
  simp only [map_sub,map_smul,LinearIsometryEquiv.apply_symm_apply] at hh
  have hQa' : Q (a:E) = (u:E) := congrArg Subtype.val hQa
  have hQb' : Q (b:E) = (v:E) := congrArg Subtype.val hQb
  rw [hQa',hQb'] at hh
  exact ⟨t,hh⟩

lemma avg_chord (ν : Measure (Rot E)) [IsFiniteMeasure ν] (hac : ν ≪ H.ρ)
    {X : U E → E} (hX : Measurable X) {C : ℝ} (hb : ∀u, ‖X u‖≤C)
    {a b : U E} (h : pairAE H X a b) : chord (avg ν X) a b := by
  let D : Submodule ℝ E := ℝ ∙ ((a:E)-(b:E))
  have hmem : ∀ᵐ R ∂ν, back X a R-back X b R∈D := by
    filter_upwards [hac.ae_le h] with R hR
    obtain ⟨t,ht⟩ := hR
    exact Submodule.mem_span_singleton.mpr ⟨t,ht.symm⟩
  have hint := (back_integrable H (ν:=ν) hX hb a).sub (back_integrable H (ν:=ν) hX hb b)
  have hfix : D.reflection (avg ν X a-avg ν X b)=avg ν X a-avg ν X b := by
    rw [avg,avg,← integral_sub (back_integrable H hX hb a) (back_integrable H hX hb b)]
    change D.reflection.toLinearIsometry (∫ R, back X a R-back X b R ∂ν) = _
    rw [← D.reflection.toLinearIsometry.integral_comp_comm]
    exact integral_congr_ae (hmem.mono fun R hR => D.reflection_mem_subspace_eq_self hR)
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp ((D.reflection_eq_self_iff _).mp hfix)
  exact ⟨t,ht.symm⟩

lemma avg_homothety (hd : 3≤Module.finrank ℝ E)
    (ν : Measure (Rot E)) [IsFiniteMeasure ν] (hac : ν ≪ H.ρ)
    {X : U E → E} (hX : Measurable X) {C : ℝ} (hb : ∀u, ‖X u‖≤C)
    {a b : U E} (hd0 : -1<⟪(a:E),(b:E)⟫_ℝ) (hd1 : ⟪(a:E),(b:E)⟫_ℝ<1)
    (h : pairAE H X a b) : ∃ r : ℝ, ∃ t : E, ∀u, avg ν X u=r • (u:E)+t := by
  obtain ⟨ε,hε,hc⟩ := near_chord hd0 hd1 (avg ν X)
    (fun u v he => avg_chord H ν hac hX hb (pair_transport H h he))
    (fun u v => by
      obtain ⟨e,he,h1,h2⟩ := common_orth hd (u:E) (v:E)
      exact ⟨asUnit e he,by simpa [real_inner_comm] using h1,by simpa [real_inner_comm] using h2⟩)
  exact local_homothety hd hε (avg ν X) hc

lemma mask_probability {A : Set (Rot E)} (hA : H.ρ A ≠ 0) :
    IsProbabilityMeasure ((H.ρ A)⁻¹ • H.ρ.restrict A) := by
  constructor
  rw [Measure.smul_apply,Measure.restrict_apply_univ]
  change (H.ρ A)⁻¹ * H.ρ A=1
  exact ENNReal.inv_mul_cancel hA (measure_ne_top H.ρ A)

lemma mask_approx (hd : 3≤Module.finrank ℝ E) (K : Body E) (X : Selector K)
    {C : ℝ} (hC : 0≤C) (hb : ∀u, ‖X.x u‖≤C)
    (hlip : ∀ u v : E, |support K u-support K v|≤C*‖u-v‖)
    {a b : U E} (hd0 : -1<⟪(a:E),(b:E)⟫_ℝ) (hd1 : ⟪(a:E),(b:E)⟫_ℝ<1)
    (hp : pairAE H X.x a b) (ε : ℝ) (he : 0<ε) :
    ∃ r : ℝ, ∃ t : E, ∀ u : U E, |support K u-(r+⟪t,(u:E)⟫_ℝ)|≤ε := by
  let η := ε/(C+1)
  have hη : 0<η := div_pos he (by linarith)
  obtain ⟨A,hAm,hA,hnear⟩ := H.nearId η hη
  let ν : Measure (Rot E) := (H.ρ A)⁻¹ • H.ρ.restrict A
  letI : IsProbabilityMeasure ν := mask_probability H hA
  have hac : ν ≪ H.ρ := Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have haν : ∀ᵐ R ∂ν, R∈A := Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem hAm)
  obtain ⟨r,t,hrt⟩ := avg_homothety H hd ν hac X.meas hb hd0 hd1 hp
  refine ⟨r,t,fun u => ?_⟩
  have hi : ⟪avg ν X.x u,(u:E)⟫_ℝ = r+⟪t,(u:E)⟫_ℝ := by
    rw [hrt,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit_norm]
    ring
  have hback : ∀ R : Rot E, ⟪back X.x u R,(u:E)⟫_ℝ=support K (R (u:E)) := by
    intro R
    rw [show support K (R (u:E))=support K ((rotateUnit R u : U E):E) by rfl,← X.attains (rotateUnit R u),back]
    rw [← R.inner_map_map (R.symm (X.x (rotateUnit R u))) (u:E)]
    simp
  have hi0 : (∫ R : Rot E, support K (u:E) ∂ν)=support K (u:E) := by simp
  rw [← hi,avg_inner H ν X.meas hb u u,← hi0]
  rw [← integral_sub (integrable_const _) ((back_integrable H X.meas hb u).inner_const (u:E))]
  have hnorm : ∀ᵐ R ∂ν, ‖support K (u:E)-⟪back X.x u R,(u:E)⟫_ℝ‖≤ε := by
    filter_upwards [haν] with R hR
    rw [Real.norm_eq_abs,hback,abs_sub_comm]
    exact (hlip (R (u:E)) u).trans ((mul_le_mul_of_nonneg_left (hnear R hR u) hC).trans (by
      dsimp [η]; have hf : 0<C+1 := by linarith
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hf).mpr
      nlinarith))
  simpa [Measure.real,Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hnorm

end
end Hoehner
