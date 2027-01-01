import RealModel
import TailMode
import NearOne

noncomputable section
open Filter Finset Set Metric Real
open scoped BigOperators Topology
namespace DivisorMode

lemma shift_contDiff {H:ℂ→ℂ} (hH:Differentiable ℂ H) : ContDiff ℝ 1 (shiftReal H):=by
  unfold shiftReal; exact (contDiff_id.neg.mul (realF_contDiff hH.deriv.deriv)).div_const _

-- All nearby normalized coefficients tend uniformly to the same constant.
lemma ratio_near_one {N:ℕ→ℕ→ℕ} {H:ℂ→ℂ} (hd:Differentiable ℂ H) (h:RealExpanded N H)
    {η:ℝ} (hη:0<η) : ∃ δ:ℝ,0<δ ∧ δ≤1/4 ∧ ∀ᶠ x:ℕ in atTop,
      ∀ k:ℕ, |(k:ℝ)/lam x-1|<δ → |ratioCount N x k-realF H 1|≤η := by
  obtain ⟨D,hD,Hexp⟩:=h
  have hf:ContinuousAt (realF H) 1:=(realF_contDiff hd (n:=0)).continuous.continuousAt
  obtain ⟨δ1,hδ1,hf'⟩:=Metric.continuousAt_iff.mp hf (η/3) (by positivity)
  have hs:ContinuousAt (shiftReal H) 1:=(shift_contDiff hd).continuous.continuousAt
  obtain ⟨δ2,hδ2,hs'⟩:=Metric.continuousAt_iff.mp hs 1 (by norm_num)
  let δ:=min (min δ1 δ2) (1/4:ℝ)
  have hδ:0<δ:=lt_min (lt_min hδ1 hδ2) (by norm_num)
  have hδmax:δ≤1/4:=min_le_right _ _
  refine ⟨δ,hδ,hδmax,?_⟩
  let U:=|shiftReal H 1|+1
  have hU:0≤U:=by unfold U; positivity
  filter_upwards [Hexp,lam_tendsto.eventually (eventually_ge_atTop (max 1 (3*(D+U)/η)))] with x he hl
  have hl1:1≤lam x:=(le_max_left _ _).trans hl
  have hl0:0<lam x:=by linarith
  have hb:3*(D+U)/η≤lam x:=(le_max_right _ _).trans hl
  intro k hk
  let r:ℝ:=(k:ℝ)/lam x
  have hr: |r-1|<δ:=hk
  have hrc:central x k:=by
    have H:=abs_lt.mp hr
    have hpos:0<r:=by linarith
    refine ⟨?_,by change 1/2≤r;linarith,by change r≤3/2;linarith⟩
    exact Nat.pos_of_ne_zero (fun he=>by simp [r,he] at hpos)
  have hδa:δ≤δ1:=(min_le_left _ _).trans (min_le_left _ _)
  have hδb:δ≤δ2:=(min_le_left _ _).trans (min_le_right _ _)
  have Hf:|realF H r-realF H 1|<η/3:=by simpa [Real.dist_eq] using hf' (show dist r 1<δ1 by simpa [Real.dist_eq] using hr.trans_le hδa)
  have Hs:|shiftReal H r-shiftReal H 1|<1:=by simpa [Real.dist_eq] using hs' (show dist r 1<δ2 by simpa [Real.dist_eq] using hr.trans_le hδb)
  have HsU:|shiftReal H r|≤U:=by unfold U; linarith [abs_le.mp Hs.le,abs_sub_abs_le_abs_sub (shiftReal H r) (shiftReal H 1)]
  have Hex:=he k hrc
  have Hbound:D/(lam x)^2+U/lam x≤η/3:=by
    have H1:D/(lam x)^2≤D/lam x:=div_le_div_of_nonneg_left hD hl0 (by nlinarith)
    have H2:(D+U)/lam x≤η/3:=by apply (div_le_iff₀ hl0).mpr; have:= (div_le_iff₀ hη).mp hb; nlinarith
    linarith [show D/lam x+U/lam x=(D+U)/lam x by ring]
  calc
    _≤|ratioCount N x k-(realF H r+shiftReal H r/lam x)|+|shiftReal H r/lam x|+|realF H r-realF H 1|:=by
      have H:ratioCount N x k-realF H 1=(ratioCount N x k-(realF H r+shiftReal H r/lam x))+shiftReal H r/lam x+(realF H r-realF H 1):=by ring
      rw [H]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _≤D/(lam x)^2+U/lam x+η/3:=by rw [abs_div,abs_of_pos hl0]; linarith [div_le_div_of_nonneg_right HsU hl0.le]
    _≤_:=by linarith

lemma floor_offset : ∀ᶠ x:ℕ in atTop, |(⌊lam x⌋₊:ℝ)-lam x|≤1:=by
  filter_upwards [lam_eventually_pos] with x hx
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (lam x)],by linarith [Nat.floor_le hx.le]⟩
lemma floor_ratio_one : Tendsto (fun x:ℕ=>(⌊lam x⌋₊:ℝ)/lam x) atTop (𝓝 1):=by
  have H:Tendsto (fun x:ℕ=>(lam x)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp lam_tendsto
  have H':Tendsto (fun x:ℕ=>((⌊lam x⌋₊:ℝ)-lam x)/lam x) atTop (𝓝 0):=by
    apply squeeze_zero_norm' _ H
    filter_upwards [floor_offset,lam_eventually_pos] with x hx hp
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hp]; exact (div_le_div_of_nonneg_right hx hp.le).trans_eq (one_div _)
  have HH:Tendsto (fun x:ℕ=>1+((⌊lam x⌋₊:ℝ)-lam x)/lam x) atTop (𝓝 1):=by simpa using H'.const_add 1
  apply HH.congr' _; filter_upwards [lam_eventually_pos] with x hx; field_simp [hx.ne'] <;> ring
lemma floor_scaled_pois (st:StirlingPrior) : Tendsto (fun x:ℕ=>scaledPois x ⌊lam x⌋₊) atTop (𝓝 1):=central_poisson st lam_tendsto floor_offset
lemma scale_ratio {N:ℕ→ℕ→ℕ} {x k:ℕ} (hx:0<x) (hl:0<lam x) :
    scale x*(N x k:ℝ)=scaledPois x k*ratioCount N x k :=by
  unfold scale scaledPois ratioCount; field_simp [show (x:ℝ)≠0 by positivity,(pois_pos hl k).ne'] <;> ring
lemma floor_ratio_count_limit {N:ℕ→ℕ→ℕ} {H:ℂ→ℂ} (hd:Differentiable ℂ H) (h:RealExpanded N H) :
    Tendsto (fun x:ℕ=>ratioCount N x ⌊lam x⌋₊) atTop (𝓝 (realF H 1)):=by
  apply Metric.tendsto_nhds.mpr; intro η hη
  obtain ⟨δ,hδ,_,H⟩:=ratio_near_one hd h (show 0<η/2 by positivity)
  have Hr:=floor_ratio_one.eventually (Metric.ball_mem_nhds 1 hδ)
  filter_upwards [H,Hr] with x h1 h2
  rw [Real.dist_eq] at h2
  rw [Real.dist_eq]; exact (h1 _ h2).trans_lt (by linarith)
lemma floor_count_limit {N:ℕ→ℕ→ℕ} {H:ℂ→ℂ} (hd:Differentiable ℂ H) (h:RealExpanded N H) (st:StirlingPrior) :
    Tendsto (fun x:ℕ=>scale x*(N x ⌊lam x⌋₊:ℝ)) atTop (𝓝 (realF H 1)):=by
  have HH:= (floor_scaled_pois st).mul (floor_ratio_count_limit hd h)
  have H':Tendsto (fun x:ℕ=>scaledPois x ⌊lam x⌋₊*ratioCount N x ⌊lam x⌋₊) atTop (𝓝 (realF H 1)):=by simpa [Pi.mul_apply] using HH
  apply H'.congr' _; filter_upwards [eventually_gt_atTop (0:ℕ),lam_eventually_pos] with x hx hl
  exact (scale_ratio hx hl).symm
end DivisorMode
