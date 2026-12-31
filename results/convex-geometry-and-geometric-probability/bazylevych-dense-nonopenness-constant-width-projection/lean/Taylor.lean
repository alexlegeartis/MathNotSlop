import Patch
import Mathlib.Analysis.Calculus.MeanValue
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 60000
set_option maxRecDepth 2048
namespace Baz
open Set Filter Metric
open scoped Topology InnerProductSpace
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma quad_hasDeriv (B : F→L[ℝ] F→L[ℝ] ℝ) (hB : ∀ x y, B x y=B y x) (w : F) :
    HasFDerivAt (fun x=>(1/2:ℝ)*B x x) (B w) w := by
  have hh := B.hasFDerivAt.clm_apply (hasFDerivAt_id w)
  have he := hh.const_smul (1/2:ℝ)
  have hEq : (1/2:ℝ) • (B w ∘SL ContinuousLinearMap.id ℝ F+B.flip (id w))=B w := by
    ext v
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.flip_apply,smul_eq_mul,id_eq,hB v w]
    ring
  rw [hEq] at he
  exact he

lemma taylor_hasDeriv {H : F→ℝ} {u : F}
    (hB : ∀ x y, D2 H u x y=D2 H u y x) (w : F) :
    HasFDerivAt (taylor2 H u) (fderiv ℝ H u+D2 H u w) w := by
  have h := (fderiv ℝ H u).hasFDerivAt.add (quad_hasDeriv (D2 H u) hB w)
  have hh := h.const_add (H u)
  apply hh.congr_of_eventuallyEq
  filter_upwards with x
  change H u+fderiv ℝ H u x+(1/2:ℝ)*D2 H u x x=H u+(fderiv ℝ H u x+(1/2:ℝ)*D2 H u x x)
  ring

lemma taylor_smooth (H : F→ℝ) (u : F) : ContDiff ℝ 2 (taylor2 H u) := by
  unfold taylor2
  exact (contDiff_const.add (fderiv ℝ H u).contDiff).add
    (contDiff_const.mul ((D2 H u).contDiff.clm_apply contDiff_id))

lemma translated_hasDeriv {f : F→ℝ} (u w : F) (hf : DifferentiableAt ℝ f (u+w)) :
    HasFDerivAt (fun x=>f (u+x)) (fderiv ℝ f (u+w)) w := by
  have hh := hf.hasFDerivAt.comp w ((hasFDerivAt_id w).const_add u)
  rw [ContinuousLinearMap.comp_id] at hh
  exact hh

lemma terr_derivatives {H : F→ℝ} {u : F} (hB : ∀ x y, D2 H u x y=D2 H u y x)
    (w : F) (hs : ContDiffAt ℝ 2 H (u+w)) :
    ContDiffAt ℝ 2 (terr H u) w ∧
      fderiv ℝ (terr H u) w=fderiv ℝ H u+D2 H u w-fderiv ℝ H (u+w) ∧
      D2 (terr H u) w=D2 H u-D2 H (u+w) := by
  have hs' : ContDiffAt ℝ 2 (fun x=>H (u+x)) w := by
    exact hs.comp w (contDiffAt_const.add contDiffAt_id)
  have hsR : ContDiffAt ℝ 2 (terr H u) w := (taylor_smooth H u).contDiffAt.sub hs'
  have he (v : F) (hv : ContDiffAt ℝ 2 H (u+v)) :
      fderiv ℝ (terr H u) v=fderiv ℝ H u+D2 H u v-fderiv ℝ H (u+v) :=
    ((taylor_hasDeriv hB v).sub (translated_hasDeriv u v (hv.differentiableAt (by norm_num)))).fderiv
  refine ⟨hsR,he w hs,?_⟩
  have hlocal : ∀ᶠ v : F in 𝓝 w, ContDiffAt ℝ 2 H (u+v) := by
    exact (continuous_const.add continuous_id).continuousAt.eventually (hs.eventually (by norm_num))
  have he' : fderiv ℝ (terr H u) =ᶠ[𝓝 w] (fun v=>fderiv ℝ H u+D2 H u v-fderiv ℝ H (u+v)) := by
    filter_upwards [hlocal] with v hv
    exact he v hv
  have hd := ((hs.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp
    w ((hasFDerivAt_id w).const_add u)
  have hd' : HasFDerivAt (fun v=>fderiv ℝ H (u+v)) (D2 H (u+w)) w := by
    rw [ContinuousLinearMap.comp_id] at hd
    exact hd
  have hh := ((D2 H u).hasFDerivAt.const_add (fderiv ℝ H u)).sub hd'
  change fderiv ℝ (fderiv ℝ (terr H u)) w=D2 H u-D2 H (u+w)
  rw [he'.fderiv_eq]
  exact hh.fderiv

/-- Iterated ordinary mean-value estimates give the Taylor remainder and its
first two derivatives, with the exact orders 3, 2 and 1. -/
theorem taylorPrior : TaylorPrior F := by
  intro H u hH
  letI : NormedAddCommGroup (F→L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (F→L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (F→L[ℝ] F→L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (F→L[ℝ] F→L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (F→L[ℝ] F→L[ℝ] F→L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let G := terr H u
  have hB : ∀ x y, D2 H u x y=D2 H u y x := hH.isSymmSndFDerivAt (by norm_num [minSmoothness])
  let D3 := fderiv ℝ (D2 H)
  have h3c : ContinuousAt D3 u :=
    (((hH.fderiv_right (m:=2) (by norm_num)).fderiv_right (m:=1) (by norm_num)).fderiv_right (m:=0) (by norm_num)).continuousAt
  let K := ‖D3 u‖+1
  have hK : 0<K := by dsimp [K]; positivity
  have hbound : ∀ᶠ x in 𝓝 u, ‖D3 x‖<K :=
    continuous_norm.continuousAt.comp h3c |>.eventually_lt continuousAt_const (by dsimp [K]; linarith)
  have hlocal : ∀ᶠ x in 𝓝 u, ContDiffAt ℝ 3 H x ∧ ‖D3 x‖<K :=
    (hH.eventually (by norm_num)).and hbound
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp hlocal
  let r := R/2
  have hr : 0<r := by dsimp [r]; positivity
  have hsmall (x : F) (hx : x∈closedBall u r) : ContDiffAt ℝ 3 H x ∧ ‖D3 x‖≤K := by
    have hh := hball (show x∈ball u R by
      rw [mem_ball]; have h := (mem_closedBall.mp hx); change dist x u≤R/2 at h; linarith)
    exact ⟨hh.1,hh.2.le⟩
  have hd2 (x : F) (hx : x∈closedBall u r) : DifferentiableAt ℝ (D2 H) x :=
    (((hsmall x hx).1.fderiv_right (m:=2) (by norm_num)).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hh (w : F) (hw : ‖w‖≤r) : (u+w)∈closedBall u r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    exact hw
  have hder (w : F) (hw : ‖w‖≤r) : ContDiffAt ℝ 2 G w ∧
      fderiv ℝ G w=fderiv ℝ H u+D2 H u w-fderiv ℝ H (u+w) ∧
      D2 G w=D2 H u-D2 H (u+w) :=
    terr_derivatives hB w ((hsmall _ (hh w hw)).1.of_le (by norm_num))
  have hD2 (w : F) (hw : ‖w‖≤r) : ‖D2 G w‖≤K*‖w‖ := by
    have hu : u∈closedBall u r := by simp [hr.le]
    have h := (convex_closedBall u r).norm_image_sub_le_of_norm_fderiv_le hd2
      (fun x hx=>(hsmall x hx).2) hu (hh w hw)
    rw [add_sub_cancel_left] at h
    rw [(hder w hw).2.2,norm_sub_rev]
    exact h
  have h0 : ‖(0:F)‖≤r := by simpa using hr.le
  have hfirst0 : fderiv ℝ G 0=0 := by rw [(hder 0 h0).2.1,map_zero,add_zero,add_zero,sub_self]
  have hval0 : G 0=0 := by simp [G,terr,taylor2,map_zero]
  have hD1 (w : F) (hw : ‖w‖≤r) : ‖fderiv ℝ G w‖≤K*‖w‖^2 := by
    have hf (x : F) (hx : x∈closedBall 0 ‖w‖) : DifferentiableAt ℝ (fderiv ℝ G) x := by
      rw [mem_closedBall,dist_zero_right] at hx
      exact ((hder x (hx.trans hw)).1.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
    have hb (x : F) (hx : x∈closedBall 0 ‖w‖) : ‖D2 G x‖≤K*‖w‖ := by
      rw [mem_closedBall,dist_zero_right] at hx
      exact (hD2 x (hx.trans hw)).trans (mul_le_mul_of_nonneg_left hx hK.le)
    have h := (convex_closedBall (0:F) ‖w‖).norm_image_sub_le_of_norm_fderiv_le hf hb
      (show (0:F)∈closedBall 0 ‖w‖ by simp) (show w∈closedBall 0 ‖w‖ by simp)
    rw [hfirst0,sub_zero,sub_zero] at h
    calc
      ‖fderiv ℝ G w‖≤(K*‖w‖)*‖w‖ := h
      _=K*‖w‖^2 := by ring
  refine ⟨K,hK,r,hr,fun w hw=>⟨(hder w hw).1,?_,hD1 w hw,hD2 w hw⟩⟩
  have hf (x : F) (hx : x∈closedBall 0 ‖w‖) : DifferentiableAt ℝ G x := by
    rw [mem_closedBall,dist_zero_right] at hx
    exact (hder x (hx.trans hw)).1.differentiableAt (by norm_num)
  have hb (x : F) (hx : x∈closedBall 0 ‖w‖) : ‖fderiv ℝ G x‖≤K*‖w‖^2 := by
    rw [mem_closedBall,dist_zero_right] at hx
    exact (hD1 x (hx.trans hw)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) hK.le)
  have hb' := (convex_closedBall (0:F) ‖w‖).norm_image_sub_le_of_norm_fderiv_le hf hb
    (show (0:F)∈closedBall 0 ‖w‖ by simp) (show w∈closedBall 0 ‖w‖ by simp)
  rw [hval0,sub_zero,sub_zero,Real.norm_eq_abs] at hb'
  change |G w|≤K*‖w‖^3
  calc
    |G w|≤(K*‖w‖^2)*‖w‖ := hb'
    _=K*‖w‖^3 := by ring

end Baz
