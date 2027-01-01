import MomentIBP
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace PairSampling

def mean (B:Base) (r:ℝ) : ℝ := moment B 3 r/moment B 2 r
def var (B:Base) (r:ℝ) : ℝ := moment B 4 r/moment B 2 r-(mean B r)^2
lemma mean_pos (B:Base) {r:ℝ} (hr:0<r) : 0<mean B r:=div_pos (moment_pos B 3 hr) (moment_pos B 2 hr)
lemma mean_deriv (B:Base) {r:ℝ} (hr:0<r) : HasDerivAt (mean B) (-var B r) r := by
  have H := (moment_deriv B 3 hr).div (moment_deriv B 2 hr) (moment_pos B 2 hr).ne'
  unfold var mean
  have he : -(moment B 4 r/moment B 2 r-(moment B 3 r/moment B 2 r)^2)=
      (-moment B 4 r*moment B 2 r-moment B 3 r*(-moment B 3 r))/(moment B 2 r)^2 := by
    field_simp [(moment_pos B 2 hr).ne'] <;> ring
  rw [he]; exact H
lemma var_bound (B:Base) {r:ℝ} (hr:0<r) : var B r≤(mean B r)^2/3 := variance_bound B hr

def reciprocalGap (A:ℝ→ℝ) (B:Base) (r:ℝ) : ℝ := (A r)⁻¹-(mean B r)⁻¹
lemma reciprocal_gap_deriv_pos {A Ap:ℝ→ℝ} (B:Base) {r:ℝ} (hr:0<r)
    (ha:0<A r) (hd:HasDerivAt A (Ap r) r) (hs:Ap r< -(A r)^2/3) :
    ∃ d:ℝ,0<d ∧ HasDerivAt (reciprocalGap A B) d r := by
  have hm:=mean_pos B hr
  have hd' := (hd.inv ha.ne').sub ((mean_deriv B hr).inv hm.ne')
  refine ⟨-(Ap r)/(A r)^2-var B r/(mean B r)^2,?_,?_⟩
  · have H1:(1:ℝ)/3 < -(Ap r)/(A r)^2:=(lt_div_iff₀ (sq_pos_of_pos ha)).mpr (by linarith)
    have H2:var B r/(mean B r)^2≤1/3:=(div_le_iff₀ (sq_pos_of_pos hm)).mpr (by linarith [var_bound B hr])
    linarith
  · have he : reciprocalGap A B=A⁻¹-(mean B)⁻¹:=rfl
    rw [he]
    simpa only [neg_neg] using hd'

def objective (P:ℝ→ℝ) (B:Base) (r:ℝ) : ℝ := P r*moment B 2 r
lemma objective_deriv {P A:ℝ→ℝ} (B:Base) {r:ℝ} (hr:0<r) (hp:HasDerivAt P (P r*A r) r) :
    HasDerivAt (objective P B) (objective P B r*(A r-mean B r)) r := by
  have H := hp.mul (moment_deriv B 2 hr)
  unfold objective mean
  have he : P r*moment B 2 r*(A r-moment B 3 r/moment B 2 r)=P r*A r*moment B 2 r+P r*(-moment B 3 r):=by field_simp [(moment_pos B 2 hr).ne'] <;> ring
  rw [he]; exact H

-- A positive function going to zero at both endpoints has an interior
-- maximizer, by applying the extreme value theorem to a compact interval.
lemma interior_max_exists {F:ℝ→ℝ} {a:ℝ} (hc:ContinuousOn F (Ioi a))
    (hpos:∀ x, a<x → 0<F x) (hlo:Tendsto F (𝓝[>] a) (𝓝 0))
    (hhi:Tendsto F atTop (𝓝 0)) : ∃ x:ℝ,a<x ∧ ∀ y:ℝ,a<y → F y≤F x := by
  let z:=a+1
  have hz:a<z:=by dsimp [z]; linarith
  have hp:=hpos z hz
  have Hlo:=hlo.eventually (Iio_mem_nhds hp)
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhdsWithin_iff.mp Hlo
  let l:=a+min (ε/2) (1/2)
  have hl:a<l:=by dsimp [l]; exact lt_add_of_pos_right _ (lt_min (by positivity) (by norm_num))
  have hlz:l<z:=by dsimp [l,z]; linarith [min_le_right (ε/2) (1/2:ℝ)]
  have hsmall : ∀ y:ℝ,a<y → y<l → F y<F z := by
    intro y hy hyl
    apply hball
    refine ⟨?_,hy⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hy)]
    dsimp [l] at hyl
    linarith [min_le_left (ε/2) (1/2:ℝ)]
  obtain ⟨K,hK⟩:=eventually_atTop.1 (hhi.eventually (Iio_mem_nhds hp))
  let u:=max K (z+1)
  have hzu:z<u:=by dsimp [u]; linarith [le_max_right K (z+1)]
  obtain ⟨x,hx,hmax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (hlz.le.trans hzu.le))
    (hc.mono (show Icc l u⊆Ioi a from fun y hy=>hl.trans_le hy.1))
  refine ⟨x,hl.trans_le hx.1,?_⟩
  intro y hy
  have hzx:=hmax (show z∈Icc l u from ⟨hlz.le,hzu.le⟩)
  by_cases hyl:y<l
  · exact (hsmall y hy hyl).le.trans hzx
  by_cases hyu:u<y
  · exact (hK y ((le_max_left K (z+1)).trans hyu.le)).le.trans hzx
  · exact hmax ⟨le_of_not_gt hyl,le_of_not_gt hyu⟩

-- Stronger than checking every stationary point separately: the reciprocal
-- gap is strictly increasing throughout the domain. The unique zero is the
-- maximizer, and the objective is strictly increasing then decreasing.
theorem unique_peak (B:Base) (P A Ap:ℝ→ℝ) {a:ℝ} (ha:0≤a)
    (hp:∀ r,a<r → 0<P r) (hP:∀ r,a<r → HasDerivAt P (P r*A r) r)
    (hA:∀ r,a<r → 0<A r) (hAd:∀ r,a<r → HasDerivAt A (Ap r) r)
    (hAs:∀ r,a<r → Ap r< -(A r)^2/3)
    (hlo:Tendsto (objective P B) (𝓝[>] a) (𝓝 0))
    (hhi:Tendsto (objective P B) atTop (𝓝 0)) :
    ∃ x:ℝ,a<x ∧ (∀ y,a<y → objective P B y≤objective P B x) ∧
      (∀ y,a<y → objective P B y=objective P B x → y=x) ∧
      StrictMonoOn (objective P B) (Ioo a x) ∧ StrictAntiOn (objective P B) (Ioi x) := by
  let F:=objective P B
  let G:=reciprocalGap A B
  have hF (r:ℝ) (hr:a<r) : HasDerivAt F (F r*(A r-mean B r)) r := objective_deriv B (ha.trans_lt hr) (hP r hr)
  have hFc : ContinuousOn F (Ioi a) := fun r hr=>(hF r hr).continuousAt.continuousWithinAt
  have hFp (r:ℝ) (hr:a<r) : 0<F r:=mul_pos (hp r hr) (moment_pos B 2 (ha.trans_lt hr))
  have hG (r:ℝ) (hr:a<r) := reciprocal_gap_deriv_pos B (ha.trans_lt hr) (hA r hr) (hAd r hr) (hAs r hr)
  have hGmono : StrictMonoOn G (Ioi a) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi a)
    · intro r hr; obtain ⟨d,hd,H⟩:=hG r hr; exact H.continuousAt.continuousWithinAt
    · rw [interior_Ioi]; intro r hr; obtain ⟨d,hd,H⟩:=hG r hr; simpa [G,H.deriv] using hd
  obtain ⟨x,hx,hmax⟩:=interior_max_exists hFc hFp hlo hhi
  have hlmax : IsLocalMax F x:=by apply (show IsMaxOn F (Ioi a) x from hmax).isLocalMax; exact Ioi_mem_nhds hx
  have hz:=hlmax.deriv_eq_zero
  rw [(hF x hx).deriv] at hz
  have hAx: A x=mean B x := by
    rcases mul_eq_zero.mp hz with h|h
    · exact False.elim ((hFp x hx).ne' h)
    · linarith
  have hGx:G x=0:=by unfold G reciprocalGap; rw [hAx,sub_self]
  have hleft (r:ℝ) (har:a<r) (hrx:r<x) : 0<deriv F r := by
    have H:=hGmono (show r∈Ioi a from har) hx hrx
    rw [hGx] at H
    change (A r)⁻¹-(mean B r)⁻¹<0 at H
    have H' : mean B r<A r := by
      by_contra! h; have hh:=inv_anti₀ (hA r har) h; linarith
    rw [(hF r har).deriv]; exact mul_pos (hFp r har) (sub_pos.mpr H')
  have hright (r:ℝ) (hxr:x<r) : deriv F r<0 := by
    have har:=hx.trans hxr
    have H:=hGmono hx (show r∈Ioi a from har) hxr
    rw [hGx] at H
    change 0<(A r)⁻¹-(mean B r)⁻¹ at H
    have H' : A r<mean B r := by
      by_contra! h; have hh:=inv_anti₀ (mean_pos B (ha.trans_lt har)) h; linarith
    rw [(hF r har).deriv]; exact mul_neg_of_pos_of_neg (hFp r har) (sub_neg.mpr H')
  refine ⟨x,hx,hmax,?_,?_,?_⟩
  · intro y hy he
    have Hmax : IsLocalMax F y:=by
      apply (show IsMaxOn F (Ioi a) y from fun z hz=> (hmax z hz).trans_eq he.symm).isLocalMax; exact Ioi_mem_nhds hy
    have Hy:=Hmax.deriv_eq_zero
    by_contra hne; rcases lt_or_gt_of_ne hne with hr|hr
    · linarith [hleft y hy hr]
    · linarith [hright y hr]
  · apply strictMonoOn_of_deriv_pos (convex_Ioo a x)
    · exact hFc.mono Ioo_subset_Ioi_self
    · rw [interior_Ioo]; intro r hr; exact hleft r hr.1 hr.2
  · apply strictAntiOn_of_deriv_neg (convex_Ioi x)
    · exact hFc.mono (Ioi_subset_Ioi hx.le)
    · rw [interior_Ioi]; exact hright
end PairSampling
