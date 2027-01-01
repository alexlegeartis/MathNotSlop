import ScaleOpt
import PairRot
import Mathlib.Tactic.FinCases
namespace Hoehner
open MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (H : HaarData E)
local instance : IsProbabilityMeasure H.σ := H.probS

def dirMean (v : E) : ℝ := ∫ u : U E, |⟪v,(u:E)⟫_ℝ| ∂H.σ

lemma dir_integrable (v:E) : Integrable (fun u : U E => |⟪v,(u:E)⟫_ℝ|) H.σ := by
  refine Integrable.of_bound ((continuous_const.inner continuous_subtype_val).abs.aestronglyMeasurable) ‖v‖ (ae_of_all _ ?_)
  intro u
  rw [Real.norm_eq_abs,abs_abs]
  simpa using abs_real_inner_le_norm v (u:E)

lemma dir_mean_rot (u v : U E) : dirMean H (u:E)=dirMean H (v:E) := by
  obtain ⟨R,hR,_⟩ := pair_rot u u v v (by simp [real_inner_self_eq_norm_sq,unit_norm])
  have he : R (u:E) = (v:E) := congrArg Subtype.val hR
  have hi := integral_map (H.sphereInv R).measurable.aemeasurable
    (f:=fun a:U E => |⟪(v:E),(a:E)⟫_ℝ|) (by rw [(H.sphereInv R).map_eq]; exact (dir_integrable H (v:E)).aestronglyMeasurable)
  rw [(H.sphereInv R).map_eq] at hi
  unfold dirMean
  rw [hi]
  apply integral_congr_ae
  exact ae_of_all _ fun a => by simp only [← he,rotateUnit_coe,R.inner_map_map]

lemma dir_mean_scale (u : U E) (x:E) : dirMean H x=‖x‖*dirMean H (u:E) := by
  by_cases hx : x=0
  · simp [hx,dirMean]
  let y := ‖x‖⁻¹ • x
  have hn := norm_pos_iff.mpr hx
  have hy : ‖y‖=1 := by rw [show y=‖x‖⁻¹ • x from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have hxy : ‖x‖ • y=x := by dsimp [y]; rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  have he : dirMean H y=dirMean H (u:E) := dir_mean_rot H (asUnit y hy) u
  calc
    dirMean H x=dirMean H (‖x‖ • y) := by rw [hxy]
    _=‖x‖*dirMean H y := by unfold dirMean; simp_rw [real_inner_smul_left,abs_mul,abs_of_nonneg (norm_nonneg x),integral_const_mul]
    _=_ := by rw [he]

lemma dir_mean_pos (u : U E) : 0<dirMean H (u:E) := by
  unfold dirMean
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) (dir_integrable H (u:E))]
  let A : Set (U E) := {v | 0 < |⟪(u:E),(v:E)⟫_ℝ|}
  have hA : IsOpen A := isOpen_lt continuous_const ((continuous_const.inner continuous_subtype_val).abs)
  have hU : u∈A := by simp [A,real_inner_self_eq_norm_sq,unit_norm]
  have hpos : 0<H.σ A := pos_iff_ne_zero.mpr (H.fullS A hA ⟨u,hU⟩)
  exact hpos.trans_le (measure_mono (fun v hv => ne_of_gt hv))

lemma score_two (a : Fin 2→E) (u:E) : score a u = (⟪a 0,u⟫_ℝ+⟪a 1,u⟫_ℝ+|⟪a 0-a 1,u⟫_ℝ|)/2 := by
  have h : score a u = max ⟪a 0,u⟫_ℝ ⟪a 1,u⟫_ℝ := by
    apply le_antisymm
    · apply score_le
      intro i
      fin_cases i <;> simp
    · exact max_le (score_ge a u 0) (score_ge a u 1)
  rw [h,inner_sub_left]
  by_cases he : ⟪a 0,u⟫_ℝ≤⟪a 1,u⟫_ℝ
  · rw [max_eq_right he,abs_of_nonpos (sub_nonpos.mpr he)]; ring
  · have hh := le_of_not_ge he
    rw [max_eq_left hh,abs_of_nonneg (sub_nonneg.mpr hh)]; ring

def segConst (u : U E) : ℝ := dirMean H (u:E)/2

lemma poly_two (u : U E) (a : Fin 2→E) : polyMean H.σ a = segConst H u * dist (a 0) (a 1) := by
  unfold polyMean segConst
  simp_rw [score_two]
  have hab : Integrable (fun v : U E => ⟪a 0,(v:E)⟫_ℝ + ⟪a 1,(v:E)⟫_ℝ) H.σ :=
    ((sphere_integrable H.σ).const_inner (a 0)).add ((sphere_integrable H.σ).const_inner (a 1))
  rw [integral_div,integral_add hab (dir_integrable H (a 0-a 1)),
    integral_add ((sphere_integrable H.σ).const_inner (a 0)) ((sphere_integrable H.σ).const_inner (a 1)),linear_mean_zero H,linear_mean_zero H,zero_add,zero_add]
  change dirMean H (a 0-a 1)/2 = _
  rw [dir_mean_scale H u,dist_eq_norm]
  ring

lemma diameter_attains (K : Body E) : ∃ x∈K.carrier, ∃ y∈K.carrier, dist x y=diam K.carrier := by
  obtain ⟨z,hz⟩ := K.nonempty
  obtain ⟨⟨x,y⟩,hxy,hmax⟩ := (K.compact.prod K.compact).exists_isMaxOn
    (show (K.carrier ×ˢ K.carrier).Nonempty from ⟨(z,z),hz,hz⟩) (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨x,hxy.1,y,hxy.2,le_antisymm (dist_le_diam_of_mem K.compact.isBounded hxy.1 hxy.2) ?_⟩
  exact diam_le_of_forall_dist_le dist_nonneg fun a ha b hb => hmax (show (a,b)∈K.carrier ×ˢ K.carrier from ⟨ha,hb⟩)

lemma optimum_two (u : U E) (K:Body E) : optimum H.σ K 2 = segConst H u * diam K.carrier := by
  obtain ⟨a,ha,ha'⟩ := opt_exists H.σ K 2
  obtain ⟨x,hx,y,hy,hd⟩ := diameter_attains K
  have hc : 0≤segConst H u := (div_pos (dir_mean_pos H u) (by norm_num)).le
  let b : Fin 2→E := fun i => if i=0 then x else y
  have hB : b∈feasible K 2 := by intro i; by_cases hi : i=0 <;> simp [b,hi,hx,hy]
  have h := opt_bound H K b hB
  rw [poly_two H u] at h
  have he : dist (b 0) (b 1)=diam K.carrier := by simp [b,hd]
  rw [he] at h
  refine le_antisymm ?_ h
  rw [← ha',poly_two H u]
  exact mul_le_mul_of_nonneg_left (dist_le_diam_of_mem K.compact.isBounded (ha 0) (ha 1)) hc

def width (K : Body E) (u : U E) : ℝ := support K u+support K (-(u:E))

lemma width_le_diam (K:Body E) (u:U E) : width K u≤diam K.carrier := by
  obtain ⟨x,hx,he⟩ := support_max K (u:E)
  obtain ⟨y,hy,hf⟩ := support_max K (-(u:E))
  unfold width
  rw [← he,← hf,inner_neg_right,← sub_eq_add_neg,← inner_sub_left]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by rw [unit_norm,mul_one,← dist_eq_norm]; exact dist_le_diam_of_mem K.compact.isBounded hx hy))

lemma width_cont (K:Body E) : Continuous (width K) := by
  exact ((support_cont K).comp continuous_subtype_val).add ((support_cont K).comp continuous_subtype_val.neg)

lemma width_integrable (K:Body E) : Integrable (width K) H.σ := by
  have hi := (H.sphereInv (LinearIsometryEquiv.neg ℝ)).integrable_comp_of_integrable (support_int H.σ K)
  have hn : Integrable (fun v : U E => support K (-(v:E))) H.σ := by
    simpa [Function.comp_def,rotateUnit] using hi
  exact (support_int H.σ K).add hn

lemma width_mean (K:Body E) : (∫ u, width K u ∂H.σ)=2*mean H.σ K := by
  let Q : Rot E := LinearIsometryEquiv.neg ℝ
  have hi := integral_map (H.sphereInv Q).measurable.aemeasurable
    (f:=fun u:U E => support K u) (by rw [(H.sphereInv Q).map_eq]; exact (support_int H.σ K).aestronglyMeasurable)
  rw [(H.sphereInv Q).map_eq] at hi
  have hneg : Integrable (fun u : U E => support K (-(u:E))) H.σ := by
    have H' := (H.sphereInv Q).integrable_comp_of_integrable (support_int H.σ K)
    simpa [Q,rotateUnit,Function.comp_def] using H'
  unfold width mean
  rw [integral_add (support_int H.σ K) hneg]
  have he : (∫ u : U E, support K (-(u:E)) ∂H.σ)=∫ u : U E, support K u ∂H.σ := by simpa [Q,rotateUnit] using hi.symm
  rw [he]; ring

lemma max_width (K:Body E) (u0:U E) : ∃ u:U E, width K u=diam K.carrier := by
  obtain ⟨x,hx,y,hy,hd⟩ := diameter_attains K
  by_cases hxy : x=y
  · refine ⟨u0,le_antisymm (width_le_diam K u0) ?_⟩
    rw [hxy,dist_self] at hd
    have h1 := support_ge K hx (u0:E)
    have h2 := support_ge K hx (-(u0:E))
    rw [inner_neg_right] at h2
    unfold width; linarith
  · have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let u := asUnit (‖x-y‖⁻¹ • (x-y)) (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne'])
    refine ⟨u,le_antisymm (width_le_diam K u) ?_⟩
    have h1 := support_ge K hx (u:E)
    have h2 := support_ge K hy (-(u:E))
    rw [inner_neg_right] at h2
    have he : ⟪x-y,(u:E)⟫_ℝ=diam K.carrier := by
      change ⟪x-y,‖x-y‖⁻¹ • (x-y)⟫_ℝ=diam K.carrier
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul,← dist_eq_norm,hd]
    rw [inner_sub_left] at he
    unfold width; linarith

lemma constant_width_iff (K:Body E) (u0:U E) :
    2*mean H.σ K=diam K.carrier ↔ ∃ w:ℝ, ∀u:U E, width K u=w := by
  constructor
  · intro h
    have he : ∫ u, width K u ∂H.σ = ∫ _ : U E, diam K.carrier ∂H.σ := by rw [width_mean H K,h]; simp
    have hae := (integral_eq_iff_of_ae_le (width_integrable H K) (integrable_const _) (ae_of_all _ (width_le_diam K))).mp he
    refine ⟨diam K.carrier,fun u => ?_⟩
    by_contra hn
    let A : Set (U E) := {u | width K u < diam K.carrier}
    have hA : IsOpen A := isOpen_lt (width_cont K) continuous_const
    have hu : u∈A := lt_of_le_of_ne (width_le_diam K u) hn
    apply H.fullS A hA ⟨u,hu⟩
    exact measure_mono_null (fun v hv => ne_of_lt hv) (ae_iff.mp hae)
  · rintro ⟨w,hw⟩
    obtain ⟨u,hu⟩ := max_width K u0
    rw [hw] at hu
    rw [← width_mean H K]
    simp_rw [hw]
    simpa using hu

lemma diameter_unitBall (u : U E) : diam (unitBall : Body E).carrier=2 := by
  refine le_antisymm (diam_le_of_forall_dist_le (by norm_num) ?_) ?_
  · intro x hx y hy
    change dist x (0:E) ≤ 1 at hx
    change dist y (0:E) ≤ 1 at hy
    linarith [dist_triangle x (0:E) y,dist_comm (0:E) y]
  · have hx : (u:E)∈(unitBall : Body E).carrier := by change dist (u:E) (0:E)≤1; simp [dist_zero_right,unit_norm]
    have hy : -(u:E)∈(unitBall : Body E).carrier := by change dist (-(u:E)) (0:E)≤1; simp [dist_zero_right,norm_neg,unit_norm]
    have hd := dist_le_diam_of_mem (unitBall : Body E).compact.isBounded hx hy
    rw [dist_eq_norm,sub_neg_eq_add,← two_smul ℝ,norm_smul,Real.norm_eq_abs,unit_norm] at hd
    norm_num at hd ⊢
    exact hd

theorem two_vertices (u0 : U E) (K:Body E) :
    optimum H.σ K 2 / mean H.σ K ≥ optimum H.σ (unitBall : Body E) 2 ∧
      (optimum H.σ K 2 / mean H.σ K = optimum H.σ (unitBall : Body E) 2 ↔ ∃ w:ℝ, ∀u:U E, width K u=w) := by
  have hc : 0<segConst H u0 := div_pos (dir_mean_pos H u0) (by norm_num)
  have hpos := mean_pos H K
  have hwidth : 2*mean H.σ K≤diam K.carrier := by
    rw [← width_mean H K]
    simpa using integral_mono (width_integrable H K) (integrable_const (μ:=H.σ) (diam K.carrier)) (width_le_diam K)
  rw [optimum_two H u0 K,optimum_two H u0 (unitBall : Body E),diameter_unitBall u0]
  refine ⟨(le_div_iff₀ hpos).mpr (by nlinarith [mul_le_mul_of_nonneg_left hwidth hc.le]),?_⟩
  rw [div_eq_iff hpos.ne',← constant_width_iff H K u0]
  constructor <;> intro he
  · exact (mul_left_cancel₀ hc.ne' (by linarith : segConst H u0 * (2*mean H.σ K) = segConst H u0 * diam K.carrier))
  · rw [← he]; ring
end
end Hoehner
