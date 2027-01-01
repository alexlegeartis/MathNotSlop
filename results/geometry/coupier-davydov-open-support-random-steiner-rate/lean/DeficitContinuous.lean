import SmallBall
open Set Metric MeasureTheory Filter
open scoped ENNReal symmDiff RealInnerProductSpace NNReal Topology
namespace Steiner
noncomputable section

lemma inertia_nonneg {d} (K : Body d) : 0 ≤ inertia K :=
  setIntegral_nonneg (measurable_car K) (fun _ _=>sq_nonneg _)
lemma inertia_bound {d} {R} (hR : 1≤R) {K : Body d} (hK : Good R K) :
    inertia K≤R^2*κ d := by
  have hh := setIntegral_mono_on (weight_integrable K) (integrableOn_const (C:=R^2) (finite_car K))
    (measurable_car K) (fun x hx=>by unfold weight; nlinarith [norm_bound hK hx,norm_nonneg x])
  rw [setIntegral_const,smul_eq_mul] at hh
  change _ ≤ volume.real (car K)*R^2 at hh
  have he : volume.real (car K) = κ d := hK.2.1
  rw [he,mul_comm] at hh
  exact hh
lemma deficit_bounded {d} {R} (hR : 1≤R) {K : Body d} (hK : Good R K) :
    deficit K≤R^2*κ d := by
  unfold deficit
  linarith [inertia_nonneg (B d),inertia_bound hR hK]

lemma inertia_difference {d} {R} (hR : 1≤R) {K L : Body d} (hK : Good R K) (hL : Good R L) :
    |inertia K-inertia L| ≤ R^2*gap K L := by
  let T := car K ∩ car L
  have hTm : MeasurableSet T := (measurable_car K).inter (measurable_car L)
  have h1 := setIntegral_sdiff (f:=weight) hTm (weight_integrable K) (show T ⊆ car K from inter_subset_left)
  have h2 := setIntegral_sdiff (f:=weight) hTm (weight_integrable L) (show T ⊆ car L from inter_subset_right)
  have he1 : car K \ T = car K \ car L := by ext x; simp [T]
  have he2 : car L \ T = car L \ car K := by ext x; simp [T]
  rw [he1] at h1
  rw [he2] at h2
  have hpos1 := setIntegral_nonneg (μ:=volume) ((measurable_car K).diff (measurable_car L))
    (fun x _ => sq_nonneg ‖x‖)
  have hpos2 := setIntegral_nonneg (μ:=volume) ((measurable_car L).diff (measurable_car K))
    (fun x _ => sq_nonneg ‖x‖)
  have hb1 := setIntegral_mono_on
    ((weight_integrable K).mono_set (show car K \ car L⊆car K from sdiff_subset))
    (integrableOn_const (C:=R^2) (finite_subset (K:=K) sdiff_subset))
    ((measurable_car K).diff (measurable_car L))
    (fun x hx=>by unfold weight; nlinarith [norm_bound hK hx.1,norm_nonneg x])
  have hb2 := setIntegral_mono_on
    ((weight_integrable L).mono_set (show car L \ car K⊆car L from sdiff_subset))
    (integrableOn_const (C:=R^2) (finite_subset (K:=L) sdiff_subset))
    ((measurable_car L).diff (measurable_car K))
    (fun x hx=>by unfold weight; nlinarith [norm_bound hL hx.1,norm_nonneg x])
  rw [setIntegral_const,smul_eq_mul] at hb1 hb2
  change 0 ≤ ∫ x in car K \ car L, weight x ∂volume at hpos1
  change 0 ≤ ∫ x in car L \ car K, weight x ∂volume at hpos2
  change |(∫ x in car K, weight x ∂volume)-(∫ x in car L, weight x ∂volume)| ≤ _
  rw [gap, vol,measureReal_symmDiff_eq (measurable_car K) (measurable_car L) (finite_car K) (finite_car L)]
  have hn1 : 0≤volume.real (car K \ car L)*R^2 := by positivity
  have hn2 : 0≤volume.real (car L \ car K)*R^2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

lemma deficit_continuous {d} (prior : CDVolumeLipschitz d) {R} (hR : 1≤R) :
    Continuous (fun K : State d R => deficit K.val) := by
  obtain ⟨A,hA,hAB⟩ := prior R (by linarith)
  have h : LipschitzWith ⟨R^2*A,by positivity⟩ (fun K : State d R=>deficit K.val) := by
    refine LipschitzWith.of_dist_le_mul fun K L => ?_
    change dist (deficit K.val) (deficit L.val) ≤ (R^2*A)*dist K.val L.val
    rw [Real.dist_eq]
    have he : deficit K.val-deficit L.val=inertia K.val-inertia L.val := by unfold deficit; ring
    rw [he]
    calc
      _ ≤ R^2*gap K.val L.val := inertia_difference hR K.property L.property
      _ ≤ R^2*(A*dist K.val L.val) :=
        mul_le_mul_of_nonneg_left (hAB _ _ K.property.2.2 L.property.2.2 K.property.1 L.property.1) (sq_nonneg _)
      _ = _ := by ring
  exact h.continuous

def loss {d} {R : ℝ} {hd : 0<d} (S : SteinerOp hd R) (u : Sphere d) (K : State d R) : ℝ :=
  deficit K.val-deficit (S.map (u,K)).val

lemma loss_nonneg {d} {R} (hR : 1≤R) {hd : 0<d} (S : SteinerOp hd R) (u : Sphere d) (K : State d R) :
    0≤loss S u K := (fiber_loss_bound hd hR S u K).1
lemma loss_bounded {d} {R} (hR : 1≤R) {hd : 0<d} (S : SteinerOp hd R) (u : Sphere d) (K : State d R) :
    loss S u K≤R^2*κ d := by
  unfold loss
  linarith [deficit_nonneg (S.map (u,K)).property, deficit_bounded hR K.property]

lemma loss_continuous {d} (prior : CDVolumeLipschitz d) {R} (hR : 1≤R) {hd : 0<d} (S : SteinerOp hd R) :
    Continuous (fun p : Sphere d × State d R => loss S p.1 p.2) := by
  unfold loss
  exact ((deficit_continuous prior hR).comp continuous_snd).sub ((deficit_continuous prior hR).comp S.continuous)

lemma loss_integrable {d} (prior : CDVolumeLipschitz d) {R} (hR : 1≤R) {hd : 0<d}
    (S : SteinerOp hd R) (ν : Measure (Sphere d)) [IsFiniteMeasure ν] (K : State d R) :
    Integrable (fun u=>loss S u K) ν := by
  have hc : Continuous (fun u=>loss S u K) := (loss_continuous prior hR S).comp (continuous_id.prodMk continuous_const)
  refine (integrable_const (R^2*κ d)).mono hc.measurable.aestronglyMeasurable (Eventually.of_forall fun u=>?_ )
  rw [Real.norm_of_nonneg (loss_nonneg hR S u K), Real.norm_of_nonneg (mul_nonneg (sq_nonneg R) (κ_pos d).le)]
  exact loss_bounded hR S u K

end
end Steiner
