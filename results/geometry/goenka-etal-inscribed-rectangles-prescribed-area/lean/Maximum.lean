import CovDerivative
import Inward
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace PrescribedRectangle
noncomputable section

-- Classical planar Brunn--Minkowski, exact typed dependency on compact convex bodies.
def BrunnMinkowski2 : Prop :=
  ∀ K L : Set Plane,ConvexBody K→ConvexBody L→∀ t : ℝ,0≤t→t≤1→
    (1-t)*Real.sqrt (area K)+t*Real.sqrt (area L) ≤
      Real.sqrt (area ((1-t) • K+t • L))

def objective (K : Set Plane) (R : ℝ) (v : Plane) := cov K v+R*Real.log (len v)

theorem overlap_interpolation {K : Set Plane} (hc : Convex ℝ K) (v : Plane) {t : ℝ}
    (ht : 0≤t) (ht' : t≤1) :
    (1-t) • K+t • overlap K v⊆overlap K (t • v) := by
  rintro z ⟨p,hp,q,hq,rfl⟩
  obtain ⟨p,hp,rfl⟩ := hp
  obtain ⟨q,hq,rfl⟩ := hq
  have hh := hc hp hq.2 (sub_nonneg.mpr ht') ht (by ring)
  refine ⟨hc hp hq.1 (sub_nonneg.mpr ht') ht (by ring),?_⟩
  rw [smul_add,←add_assoc] at hh
  exact hh

theorem bm_radial {K : Set Plane} (bm : BrunnMinkowski2) (hK : ConvexBody K)
    {v : Plane} (hv : 0<cov K v) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    (1-t)*Real.sqrt (area K)+t*Real.sqrt (cov K v) ≤ Real.sqrt (cov K (t • v)) := by
  have hC := cov_pos_overlap_body hK hv
  have hh := bm K (overlap K v) hK hC t ht ht'
  have hm : area ((1-t) • K+t • overlap K v) ≤ cov K (t • v) :=
    ENNReal.toReal_mono (overlap_compact hK.1 _).measure_ne_top (measure_mono (overlap_interpolation hK.2.1 v ht ht'))
  exact hh.trans (Real.sqrt_le_sqrt hm)

theorem boundary_inward {K : Set Plane} (bm : BrunnMinkowski2) (hK : ConvexBody K)
    {R : ℝ} (hR : 0<R) (hR' : R<area K/2) {v : Plane} (hv : v≠0)
    (he : cov K v=area K/4) :
    ∃ w : Plane,w≠0 ∧ area K/4<cov K w ∧ objective K R v<objective K R w := by
  let A := area K
  have hA := body_area_pos hK
  obtain ⟨c,hc,hc1,hgrow⟩ := inward_improvement hR hR' (len_pos hv)
  have hcv : 0<cov K v := by rw [he]; positivity
  have hb := bm_radial bm hK hcv hc.le hc1.le
  rw [he] at hb
  have hsqrt : Real.sqrt (area K/4)=Real.sqrt (area K)/2 := by
    rw [Real.sqrt_div hA.le]
    norm_num
  rw [hsqrt] at hb
  have hp : 0≤(1-c)*Real.sqrt (area K)+c*(Real.sqrt (area K)/2) := by positivity
  have hh : area K/4*(2-c)^2≤cov K (c • v) := by
    have hs := Real.sq_sqrt hA.le
    have hs' := Real.sq_sqrt (cov_nonneg K (c • v))
    have hsq := pow_le_pow_left₀ hp hb 2
    have he' : ((1-c)*Real.sqrt (area K)+c*(Real.sqrt (area K)/2))^2 = area K/4*(2-c)^2 := by
      calc
        _ = (Real.sqrt (area K))^2*(2-c)^2/4 := by ring
        _ = _ := by rw [hs]; ring
    rwa [he',hs'] at hsq
  obtain ⟨hg1,hg2⟩ := hgrow _ hh
  have hn : c • v≠0 := smul_ne_zero hc.ne' hv
  refine ⟨c • v,hn,hg1,?_⟩
  unfold objective
  rw [he,len_smul,abs_of_pos hc]
  exact hg2

def level (K : Set Plane) : Set Plane := {v | area K/4≤cov K v}

theorem level_compact {K : Set Plane} (hK : ConvexBody K) : IsCompact (level K) := by
  let D : Set Plane := (fun pq : Plane×Plane=>pq.2-pq.1) '' (K ×ˢ K)
  have hD : IsCompact D := (hK.1.prod hK.1).image (continuous_snd.sub continuous_fst)
  have hL : IsClosed (level K) := isClosed_le continuous_const (continuous_cov hK)
  apply hD.of_isClosed_subset hL
  intro v hv
  have hvp : 0<cov K v := (by linarith [body_area_pos hK] : 0<area K/4).trans_le hv
  have hc := cov_pos_overlap_body hK hvp
  obtain ⟨p,hp⟩ := hc.2.2.mono interior_subset
  exact ⟨(p,p+v),⟨hp.1,hp.2⟩,by simp⟩

theorem level_nonzero {K : Set Plane} (hK : ConvexBody K) :
    ∃ v : Plane,v≠0 ∧ v∈level K := by
  have hA := body_area_pos hK
  have he : cov K 0>area K/4 := by rw [cov_zero]; linarith
  have hmem : {v | area K/4<cov K v}∈𝓝 (0:Plane) :=
    (isOpen_lt continuous_const (continuous_cov hK)).mem_nhds he
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hmem
  let v : Plane := (ε/2,0)
  have hv : v≠0 := fun h=>by have hh:=congrArg Prod.fst h; change ε/2=0 at hh; linarith
  have hvm : v∈Metric.ball (0:Plane) ε := by
    rw [Metric.mem_ball,Prod.dist_eq]
    simp [v,abs_of_pos hε,hε,show ε/2<ε by linarith]
  exact ⟨v,hv,le_of_lt (show area K/4<cov K v from hball hvm)⟩

theorem objective_max {K : Set Plane} (hK : ConvexBody K)
    {R : ℝ} (hR : 0<R) :
    ∃ v : Plane,v≠0 ∧ v∈level K ∧
      ∀ w : Plane,w≠0 → w∈level K → objective K R w≤objective K R v := by
  obtain ⟨v₀,hv₀,hv₀L⟩ := level_nonzero hK
  let M := objective K R v₀
  let ε := Real.exp ((M-area K-1)/R)
  have hε : 0<ε := Real.exp_pos _
  have hlog : Real.log ε=(M-area K-1)/R := Real.log_exp _
  have hsmall (w : Plane) (hn : w≠0) (hw : len w<ε) : objective K R w<M := by
    have hL := Real.log_lt_log (len_pos hn) hw
    rw [hlog] at hL
    have he : R*((M-area K-1)/R)=M-area K-1 := by field_simp
    have hp := mul_lt_mul_of_pos_left hL hR
    rw [he] at hp
    unfold objective
    linarith [cov_le_area hK.1 w]
  have hv₀ε : ε≤len v₀ := by
    by_contra! h
    exact (lt_irrefl M) (hsmall v₀ hv₀ h)
  let S := level K∩{v | ε≤len v}
  have hS : IsCompact S := (level_compact hK).inter_right (isClosed_le continuous_const continuous_len)
  have hScont : ContinuousOn (objective K R) S := by
    unfold objective
    apply (continuous_cov hK).continuousOn.add
    apply continuousOn_const.mul
    exact continuous_len.continuousOn.log (fun v hv=>ne_of_gt (hε.trans_le hv.2))
  obtain ⟨v,hv,hmax⟩ := hS.exists_isMaxOn ⟨v₀,hv₀L,hv₀ε⟩ hScont
  have hvn : v≠0 := fun he=>by have hh : ε≤len v := hv.2; rw [he,len_zero] at hh; exact not_le_of_gt hε hh
  refine ⟨v,hvn,hv.1,?_⟩
  intro w hwn hwL
  by_cases hwε : ε≤len w
  · exact hmax ⟨hwL,hwε⟩
  · exact (hsmall w hwn (lt_of_not_ge hwε)).le.trans (hmax ⟨hv₀L,hv₀ε⟩)

theorem aligned_max_rectangle {K : Set Plane} (hK : ConvexBody K) (hs : StrictConvex ℝ K)
    {r R : ℝ} (hr : 0<r) (hR : 0<R) (hg : area K/4<cov K (r,0))
    (hmax : ∀ w : Plane,w≠0 → w∈level K → objective K R w≤objective K R (r,0)) :
    Rectangle K R := by
  let C := overlap K (r,0)
  have hA := body_area_pos hK
  have hgc : 0<cov K (r,0) := (by linarith : 0<area K/4).trans hg
  have hc : ConvexBody C := cov_pos_overlap_body hK hgc
  let l := ylo C
  let u := yhi C
  have hlu : l<u := projection_lt hc
  obtain ⟨hRad,hVert⟩ := cov_derivatives hK hs hr hgc
  have hRadLen : HasDerivAt (fun t=>len (r+t,0)) 1 0 := by
    have he : (fun t=>len (r+t,0)) =ᶠ[𝓝 (0:ℝ)] (fun t=>r+t) := by
      have hh : ∀ᶠ t : ℝ in 𝓝 0,0≤r+t := by
        have hcont : ContinuousAt (fun t : ℝ=>r+t) 0 := by fun_prop
        have hv := hcont.tendsto.eventually (Ioi_mem_nhds (show (0:ℝ)<r+0 by simpa using hr))
        exact hv.mono fun _ h=>le_of_lt h
      filter_upwards [hh] with t ht using len_horizontal ht
    exact ((hasDerivAt_id 0).const_add r).congr_of_eventuallyEq he
  have hVertLen : HasDerivAt (fun t=>len (r,t)) 0 0 := by
    have h := (hasDerivAt_const (0:ℝ) (r^2)).add ((hasDerivAt_id 0).pow 2)
    have h' : HasDerivAt (fun t : ℝ=>r^2+t^2) 0 0 := by
      change HasDerivAt (fun t : ℝ=>r^2+t^2) _ 0 at h
      simpa only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_zero,mul_one,add_zero] using h
    have hsqrt := h'.sqrt (by positivity : r^2+(0:ℝ)^2≠0)
    simpa [len] using hsqrt
  have h1 : HasDerivAt (fun t=>objective K R (r+t,0)) (-(u-l)+R/r) 0 := by
    have hn : len (r+0,0)≠0 := by simpa [len_horizontal hr.le] using hr.ne'
    have h := hRad.add ((hRadLen.log hn).const_mul R)
    change HasDerivAt (fun t=>objective K R (r+t,0)) _ 0 at h
    simpa only [l,u,C,add_zero,len_horizontal hr.le,one_div,div_eq_mul_inv,one_mul] using h
  have h2 : HasDerivAt (fun t=>objective K R (r,t)) (right K u-right K l) 0 := by
    have hn : len (r,0)≠0 := by rw [len_horizontal hr.le]; exact hr.ne'
    have h := hVert.add ((hVertLen.log hn).const_mul R)
    change HasDerivAt (fun t=>objective K R (r,t)) _ 0 at h
    simpa only [l,u,C,zero_div,mul_zero,add_zero] using h
  have hmaxR : IsLocalMax (fun t=>objective K R (r+t,0)) 0 := by
    have hcont : ContinuousAt (fun t : ℝ=>cov K (r+t,0)) 0 := (continuous_cov hK).continuousAt.comp (by fun_prop)
    have he : ∀ᶠ t : ℝ in 𝓝 0,area K/4<cov K (r+t,0) :=
      hcont.tendsto.eventually (Ioi_mem_nhds (by simpa using hg))
    have hn : ∀ᶠ t : ℝ in 𝓝 0,0<r+t := by
      have hm : ContinuousAt (fun t : ℝ=>r+t) 0 := by fun_prop
      exact hm.tendsto.eventually (Ioi_mem_nhds (by simpa using hr))
    filter_upwards [he,hn] with t ht hn'
    simpa using hmax (r+t,0) (fun h=>by have hh:=congrArg Prod.fst h; change r+t=0 at hh; linarith) ht.le
  have hmaxV : IsLocalMax (fun t=>objective K R (r,t)) 0 := by
    have hcont : ContinuousAt (fun t : ℝ=>cov K (r,t)) 0 := (continuous_cov hK).continuousAt.comp (by fun_prop)
    have he : ∀ᶠ t : ℝ in 𝓝 0,area K/4<cov K (r,t) :=
      hcont.tendsto.eventually (Ioi_mem_nhds hg)
    filter_upwards [he] with t ht using hmax (r,t) (fun h=>hr.ne' (congrArg Prod.fst h)) ht.le
  have hD1 := hmaxR.hasDerivAt_eq_zero h1
  have hD2 := hmaxV.hasDerivAt_eq_zero h2
  have harea : r*(u-l)=R := by
    have h := (eq_div_iff hr.ne').mp (show u-l=R/r by linarith)
    nlinarith
  have hRight : right K u=right K l := sub_eq_zero.mp hD2
  have hWidthL : width K l=r := overlap_width_exact hK hs hr hc (Or.inl rfl)
  have hWidthU : width K u=r := overlap_width_exact hK hs hr hc (Or.inr rfl)
  have hLeft : left K u=left K l := by
    unfold width at hWidthL hWidthU
    linarith
  have hlK := overlap_proj_subset (r,0) (projection_ylo_mem hc)
  have huK := overlap_proj_subset (r,0) (projection_yhi_mem hc)
  have hrl : left K l+r=right K l := by unfold width at hWidthL; linarith
  have hru : left K l+r=right K u := by linarith
  refine ⟨(left K l,l),(r,0),(0,u-l),left_frontier hK hlK,?_,?_,?_,?_,?_,hR⟩
  · change (left K l+r,l+0)∈frontier K
    rw [hrl,add_zero]
    exact right_frontier hK hlK
  · change (left K l+0,l+(u-l))∈frontier K
    rw [add_zero,←hLeft,show l+(u-l)=u by ring]
    exact left_frontier hK huK
  · change (left K l+r+0,l+0+(u-l))∈frontier K
    rw [add_zero,add_zero,hru,show l+(u-l)=u by ring]
    exact right_frontier hK huK
  · simp [dot]
  · rw [len_horizontal hr.le,len_vertical (sub_nonneg.mpr hlu.le)]
    exact harea

theorem strict_prescribed_rectangle (bm : BrunnMinkowski2) {K : Set Plane}
    (hK : ConvexBody K) (hs : StrictConvex ℝ K) {R : ℝ} (hR : 0<R) (hR' : R<area K/2) :
    Rectangle K R := by
  obtain ⟨v,hv,hvL,hmax⟩ := objective_max hK hR
  have hg : area K/4<cov K v := by
    have hle : area K/4≤cov K v := hvL
    by_contra! h
    have he := le_antisymm h hle
    obtain ⟨w,hw,hg,hi⟩ := boundary_inward bm hK hR hR' hv he
    exact not_lt_of_ge (hmax w hw hg.le) hi
  let r := len v
  have hr : 0<r := len_pos hv
  let c := v.1/r
  let s := v.2/r
  have hcs : c^2+s^2=1 := by
    dsimp [c,s,r]
    have h := len_sq v
    unfold sqLen at h
    have hn : len v≠0 := hr.ne'
    field_simp [hn]
    linarith
  have he : rot c s (r,0)=v := by
    apply Prod.ext <;> simp [rot,c,s,hr.ne']
  let K' := rot c s ⁻¹' K
  have hK' := rot_body_preimage hcs hK
  have hs' := rot_strict_preimage hcs hs
  have harea : area K'=area K := rot_area hcs K
  have hcov (w : Plane) : cov K' w=cov K (rot c s w) := rot_cov hcs K w
  have hobj (w : Plane) : objective K' R w=objective K R (rot c s w) := by
    unfold objective
    rw [hcov,rot_len hcs]
  have hg' : area K'/4<cov K' (r,0) := by rw [harea,hcov,he]; exact hg
  have hmax' : ∀ w : Plane,w≠0 → w∈level K' → objective K' R w≤objective K' R (r,0) := by
    intro w hwn hw
    have hn : rot c s w≠0 := fun h=>hwn (len_eq_zero.mp (by rw [←rot_len hcs,h,len_zero]))
    have hlw : rot c s w∈level K := by
      change area K/4≤cov K (rot c s w)
      change area K'/4≤cov K' w at hw
      rwa [harea,hcov] at hw
    rw [hobj,hobj,he]
    exact hmax _ hn hlw
  exact rot_rectangle hcs (aligned_max_rectangle hK' hs' hr hR hg' hmax')

#print axioms strict_prescribed_rectangle
end
end PrescribedRectangle
