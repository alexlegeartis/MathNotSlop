import EntropyProfile
import ProductNash
import ProductLimit
import AtomicHeatLimit
open Real Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace BM
def SharpNash (a : ℝ) (N : ℝ→ℝ) : Prop :=
  ∃ l>0, ∃ u>0, ∀ᶠ x in atTop, l*NashOrder a x≤N x ∧ N x≤u*NashOrder a x
def SharpHeat (γ : ℝ) (c : ℝ→ℝ) : Prop :=
  ∃ k>0, Tendsto (fun t : ℝ => Real.log (Real.log (c t))/t^(-γ)) (𝓝[>]0) (𝓝 k)
def SharpDoubleOrder (γ : ℝ) (c : ℝ→ℝ) : Prop :=
  ∃ l>0, ∃ u>0, ∀ᶠ t : ℝ in 𝓝[>]0, Real.exp (Real.exp (l*t^(-γ)))≤c t ∧ c t≤Real.exp (Real.exp (u*t^(-γ)))

theorem sharpNash_of_exp {a : ℝ} {N : ℝ→ℝ} {l u : ℝ} (hl : 0<l) (hu : 0<u)
    (h : ∀ᶠ r in atTop, l*exponentialNash a r≤N (Real.exp r) ∧ N (Real.exp r)≤u*exponentialNash a r) :
    SharpNash a N := by
  refine ⟨l,hl,u,hu,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually h,eventually_gt_atTop (0:ℝ)] with x hx hx0
  rw [←Nash_exp,Real.exp_log hx0] at hx
  exact hx

theorem atomic_sharpNash (a : ℝ) (ha : 0<a) : SharpNash a (atomicNash a) := by
  have hp := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) a
  apply sharpNash_of_exp (l := (4*(2:ℝ)^a)⁻¹) (u := 3*(2:ℝ)^a) (by positivity) (by positivity)
  have he := atomicNash_bounds a ha
  filter_upwards [he] with r hr
  simpa only [div_eq_mul_inv,mul_comm (exponentialNash a r)] using hr

theorem prod_sharpNash (K : CoinFacts) (a : ℝ) (ha : 0<a) : SharpNash a (productNash K.μ a) := by
  have hp := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) a
  apply sharpNash_of_exp (l := (8*(2:ℝ)^a)⁻¹) (u := Kbits*(2:ℝ)^a) (by positivity) (mul_pos Kbits_pos hp)
  filter_upwards [productNash_bounds K a ha] with r hr
  simpa only [div_eq_mul_inv,mul_comm (exponentialNash a r)] using hr

def invScale (c a t : ℝ) : ℝ := (c*t)^(-a⁻¹)
theorem invScale_pos {c a t : ℝ} (hc : 0<c) (ht : 0<t) : 0 < invScale c a t :=
  Real.rpow_pos_of_pos (mul_pos hc ht) _
theorem invScale_tends {c a : ℝ} (hc : 0<c) (ha : 0<a) :
    Tendsto (invScale c a) (𝓝[>]0) atTop := by
  have h : Tendsto (fun t : ℝ => c*t) (𝓝[>]0) (𝓝[>]0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun t : ℝ => c*t)
      (by simpa [id_eq] using (((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).const_mul c))
      (by filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t ht; exact mul_pos hc ht)
  exact (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos (inv_pos.mpr ha))).comp h

theorem invScale_cancel {c a t : ℝ} (hc : 0<c) (ha : 0<a) (ht : 0<t) :
    1/(c*(invScale c a t)^a)=t := by
  unfold invScale
  rw [←Real.rpow_mul (mul_nonneg hc.le ht.le)]
  have he : -(a⁻¹)*a=(-1:ℝ) := by field_simp [ha.ne']
  rw [he,Real.rpow_neg_one]
  field_simp [hc.ne',ht.ne']

theorem inverse_heat_transfer (c a k : ℝ) (hc : 0<c) (ha : 0<a) (hk : 0<k)
    (f : ℝ→ℝ)
    (h : Tendsto (fun r : ℝ => Real.log (Real.log (f (1/(c*r^a))))/r) atTop (𝓝 k)) :
    Tendsto (fun t : ℝ => Real.log (Real.log (f t))/t^(-a⁻¹)) (𝓝[>]0) (𝓝 (k*c^(-a⁻¹))) := by
  have h' := (h.comp (invScale_tends hc ha)).mul_const (c^(-a⁻¹))
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t ht
  change 0<t at ht
  change (Real.log (Real.log (f (1/(c*(invScale c a t)^a))))/invScale c a t)*c^(-a⁻¹)=_
  rw [invScale_cancel hc ha ht]
  unfold invScale
  rw [Real.mul_rpow hc.le ht.le]
  field_simp [Real.rpow_pos_of_pos hc _ |>.ne',Real.rpow_pos_of_pos ht _ |>.ne'] <;> ring

theorem atomic_sharpHeat (a : ℝ) (ha : 0<a) :
    Tendsto (fun t : ℝ => Real.log (Real.log (diagHeat a t))/t^(-a⁻¹)) (𝓝[>]0)
      (𝓝 ((2:ℝ)^(-a⁻¹))) := by
  have h := inverse_heat_transfer 2 a 1 (by norm_num) ha (by norm_num) (diagHeat a) (diag_loglog_limit a ha)
  simpa using h

theorem prod_sharpHeat (a : ℝ) (ha : 1<a) :
    Tendsto (fun t : ℝ => Real.log (Real.log (prodHeat a t))/t^(-(a-1)⁻¹)) (𝓝[>]0)
      (𝓝 (prodAlpha a*(2*a)^(-(a-1)⁻¹))) :=
  inverse_heat_transfer (2*a) (a-1) (prodAlpha a) (by linarith) (by linarith)
    (div_pos (by linarith) (by linarith)) (prodHeat a) (prod_loglog_limit a ha)

theorem H0_small_time (K : GroundStateFacts) :
    Tendsto (fun t : ℝ => H0 t/Real.exp (1/t-3)) (𝓝[>]0) (𝓝 1) := by
  have h := (H0_asymptotic K).comp (tendsto_inv_nhdsGT_zero : Tendsto (fun t : ℝ => t⁻¹) (𝓝[>]0) atTop)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t ht
  change 0<t at ht
  change H0 (1/t⁻¹)/Real.exp (t⁻¹-3)=_
  rw [one_div,inv_inv]
  simp [one_div]

end BM

