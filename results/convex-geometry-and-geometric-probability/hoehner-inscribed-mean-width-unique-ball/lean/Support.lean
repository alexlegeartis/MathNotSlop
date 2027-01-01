import CompactOpt
import Haar
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
namespace Hoehner
open MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def ballBody (c:E) (r:ℝ) (hr:0<r) : Body E where
  carrier := closedBall c r
  compact := isCompact_closedBall _ _
  convex := convex_closedBall _ _
  interior_nonempty := ⟨c,ball_subset_interior_closedBall (mem_ball_self hr)⟩

def unitBall : Body E := ballBody (0:E) 1 zero_lt_one

lemma body_bound (K : Body E) : ∃ C : ℝ, 0≤C ∧ ∀ x∈K.carrier, ‖x‖≤C := by
  obtain ⟨C,hC⟩ := K.compact.isBounded.exists_norm_le
  exact ⟨max 0 C,le_max_left _ _,fun x hx => (hC x hx).trans (le_max_right _ _)⟩

lemma support_smul (K : Body E) (u : E) {r : ℝ} (hr : 0≤r) : support K (r • u)=r*support K u := by
  obtain ⟨x,hx,he⟩ := support_max K (r • u)
  obtain ⟨y,hy,hf⟩ := support_max K u
  apply le_antisymm
  · rw [← he,real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (support_ge K hx u) hr
  · rw [← hf,← real_inner_smul_right]
    exact support_ge K hy (r • u)

lemma support_ball (c : E) (r : ℝ) (hr : 0<r) (u : U E) :
    support (ballBody c r hr) u = r+⟪c,(u:E)⟫_ℝ := by
  obtain ⟨x,hx,he⟩ := support_max (ballBody c r hr) (u:E)
  have hx' : ‖x-c‖≤r := by simpa [ballBody,dist_eq_norm] using hx
  have hw : c+r • (u:E) ∈ (ballBody c r hr).carrier := by
    change dist (c+r • (u:E)) c≤r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,unit_norm,mul_one]
  have hi := support_ge (ballBody c r hr) hw (u:E)
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit_norm,one_pow,mul_one] at hi
  have hj : ⟪x-c,(u:E)⟫_ℝ ≤ r := by
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by simpa using hx'))
  rw [inner_sub_left] at hj
  linarith

lemma support_cont (K : Body E) : Continuous (support K) := by
  obtain ⟨C,hC,hb⟩ := body_bound K
  exact (show LipschitzWith ⟨C,hC⟩ (support K) from LipschitzWith.of_dist_le_mul fun u v => by
    change dist (support K u) (support K v) ≤ C*dist u v
    simpa only [dist_eq_norm,Real.norm_eq_abs] using support_lip K hb u v).continuous

lemma support_int (σ : Measure (U E)) [IsFiniteMeasure σ] (K : Body E) :
    Integrable (fun u : U E => support K u) σ := by
  obtain ⟨C,hC,hb⟩ := body_bound K
  refine Integrable.of_bound ((support_cont K).comp continuous_subtype_val).aestronglyMeasurable C (ae_of_all _ ?_)
  intro u
  obtain ⟨x,hx,he⟩ := support_max K (u:E)
  rw [← he,Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (by simpa using hb x hx)

lemma same_support (K L : Body E) (he : ∀ u : U E, support K u=support L u) : K.carrier=L.carrier := by
  have allU (w:E) : support K w=support L w := by
    by_cases hw : w=0
    · subst w
      obtain ⟨x,hx,h⟩ := support_max K (0:E)
      obtain ⟨y,hy,h'⟩ := support_max L (0:E)
      simp at h h'
      exact h.symm.trans h'
    · have hpos : 0<‖w‖ := norm_pos_iff.mpr hw
      let u := ‖w‖⁻¹ • w
      have hu : ‖u‖=1 := by
        rw [show u=‖w‖⁻¹ • w from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne']
      have hw' : ‖w‖ • u=w := by dsimp [u]; rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]
      have hs := he (asUnit u hu)
      change support K u=support L u at hs
      rw [← hw',support_smul K u hpos.le,support_smul L u hpos.le,hs]
  have incl (A B : Body E) (hh : ∀ w:E, support A w=support B w) : A.carrier ⊆ B.carrier := by
    intro x hx
    by_contra hb
    obtain ⟨f,c,hf,hx'⟩ := geometric_hahn_banach_closed_point B.convex B.compact.isClosed hb
    let w := (InnerProductSpace.toDual ℝ E).symm f
    have H (z:E) : ⟪z,w⟫_ℝ=f z := by rw [← real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
    obtain ⟨y,hy,hy'⟩ := support_max B w
    have hxy := support_ge A hx w
    rw [hh,← hy',H,H] at hxy
    exact (not_lt_of_ge hxy) ((hf y hy).trans hx')
  exact Subset.antisymm (incl K L allU) (incl L K (fun w => (allU w).symm))

variable (H : HaarData E)
local instance : IsProbabilityMeasure H.σ := H.probS

lemma linear_mean_zero (t : E) : (∫ u : U E, ⟪t,(u:E)⟫_ℝ ∂H.σ)=0 := by
  let Q : Rot E := LinearIsometryEquiv.neg ℝ
  have hi := integral_map (H.sphereInv Q).measurable.aemeasurable
    (f := fun u : U E => ⟪t,(u:E)⟫_ℝ) (by
      rw [(H.sphereInv Q).map_eq]
      exact (continuous_const.inner continuous_subtype_val).aestronglyMeasurable)
  rw [(H.sphereInv Q).map_eq] at hi
  have hh : (∫ u : U E, ⟪t,(rotateUnit Q u : E)⟫_ℝ ∂H.σ) = -∫ u : U E, ⟪t,(u:E)⟫_ℝ ∂H.σ := by
    simp [Q,rotateUnit,inner_neg_right,integral_neg]
  linarith

lemma mean_affine (K : Body E) (r:ℝ) (t:E)
    (he : ∀ u:U E, support K u=r+⟪t,(u:E)⟫_ℝ) : mean H.σ K=r := by
  unfold mean
  simp_rw [he]
  rw [integral_add (integrable_const _) ((sphere_integrable H.σ).const_inner t),linear_mean_zero H]
  simp

lemma mean_ball (c:E) (r:ℝ) (hr:0<r) : mean H.σ (ballBody c r hr)=r :=
  mean_affine H _ r c (support_ball c r hr)

lemma mean_pos (K : Body E) : 0<mean H.σ K := by
  obtain ⟨x,hx⟩ := K.interior_nonempty
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hsub : (ballBody x (r/2) (by linarith)).carrier ⊆ K.carrier := by
    intro y hy
    apply hB
    change dist y x < r
    change dist y x ≤ r/2 at hy
    linarith
  have he (u : U E) : support (ballBody x (r/2) (by linarith)) u≤support K u := by
    obtain ⟨z,hz,hz'⟩ := support_max (ballBody x (r/2) (by linarith)) (u:E)
    rw [← hz']
    exact support_ge K (hsub hz) u
  have hm := integral_mono (support_int H.σ (ballBody x (r/2) (by linarith))) (support_int H.σ K) he
  change mean H.σ (ballBody x (r/2) (by linarith)) ≤ mean H.σ K at hm
  rw [mean_ball H] at hm
  linarith

include H in
lemma affine_ball (K : Body E) (r:ℝ) (t:E)
    (he : ∀u:U E, support K u=r+⟪t,(u:E)⟫_ℝ) : ∃ hr : 0<r, K.carrier=(ballBody t r hr).carrier := by
  have hr : 0<r := (mean_affine H K r t he) ▸ mean_pos H K
  refine ⟨hr,same_support K (ballBody t r hr) ?_⟩
  intro u
  rw [he,support_ball]

end
end Hoehner
